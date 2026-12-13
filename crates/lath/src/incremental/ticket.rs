//! Each version has one publication slot. Cancellation races publication
//! under the same lock and revokes a live exchange before unlocking.

use crate::worker::Cancellation;
use std::sync::{Arc, Mutex};

enum Phase {
    Waiting,
    Running(Option<Cancellation>),
    Cancelled,
    Stale,
    Published,
}

pub(super) const STALE: &str = "incremental.stale";
const CANCELLED: &str = "incremental.cancelled";

/// A single-use, session-local capability for one immutable input version.
/// Clones can be passed to another thread to interrupt an ongoing check.
#[derive(Clone)]
pub struct Ticket {
    pub(super) generation: u64,
    key: String,
    phase: Arc<Mutex<Phase>>,
}

impl Ticket {
    pub(super) fn new(generation: u64, key: String) -> Self {
        Self {
            generation,
            key,
            phase: Arc::new(Mutex::new(Phase::Waiting)),
        }
    }

    pub(super) fn current(&self, current: Option<&Self>) -> bool {
        current.is_some_and(|other| Arc::ptr_eq(&self.phase, &other.phase))
    }

    pub(super) fn matches(&self, key: &str) -> bool {
        self.key == key
    }

    pub(super) fn start(&self, cancellation: Option<Cancellation>) -> Result<(), &'static str> {
        let mut slot = self.phase.lock().map_err(|_| STALE)?;
        match *slot {
            Phase::Waiting => {
                *slot = Phase::Running(cancellation);
                Ok(())
            }
            Phase::Cancelled => Err(CANCELLED),
            _ => Err(STALE),
        }
    }

    pub(super) fn running(&self) -> bool {
        self.phase
            .lock()
            .is_ok_and(|slot| matches!(*slot, Phase::Running(_)))
    }

    pub(super) fn published(&self) -> bool {
        self.phase
            .lock()
            .is_ok_and(|slot| matches!(*slot, Phase::Published))
    }

    pub(super) fn publish(&self) -> Result<(), &'static str> {
        let mut slot = self.phase.lock().map_err(|_| STALE)?;
        match *slot {
            Phase::Running(_) => {
                *slot = Phase::Published;
                Ok(())
            }
            Phase::Cancelled => Err(CANCELLED),
            _ => Err(STALE),
        }
    }

    fn stop(&self, next: Phase) {
        if let Ok(mut slot) = self.phase.lock() {
            match &*slot {
                Phase::Running(Some(active)) => active.cancel(),
                Phase::Waiting | Phase::Running(None) => (),
                _ => return,
            }
            *slot = next;
        }
    }

    pub fn cancel(&self) {
        self.stop(Phase::Cancelled);
    }

    pub fn supersede(&self) {
        self.stop(Phase::Stale);
    }
}
