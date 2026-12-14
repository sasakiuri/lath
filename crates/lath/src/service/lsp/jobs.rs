//! One serial service session. A cancellation handle is attached only during
//! this job, so a late cancellation cannot revoke a subsequent request.
use super::{
    super::{Call, Params, Session},
    text::Document,
    views,
};
use crate::{parser, worker::Cancellation};
use serde_json::Value;
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Task {
    Check,
    Hover(usize),
    Tokens,
    Format,
}

#[derive(Default)]
struct Control {
    cancelled: bool,
    active: Option<Cancellation>,
}

#[derive(Clone)]
pub(super) struct Job {
    pub task: Task,
    pub id: Option<Value>,
    pub doc: Arc<Document>,
    control: Arc<Mutex<Control>>,
}

pub(super) type Answer = Result<Value, (i32, &'static str)>;
pub(super) const MODIFIED: (i32, &str) = (-32801, "The document has changed");
pub(super) const CANCELLED: (i32, &str) = (-32800, "Request cancelled");

impl Job {
    pub fn new(task: Task, doc: Arc<Document>, id: Option<Value>) -> Self {
        Self {
            task,
            doc,
            id,
            control: Arc::default(),
        }
    }

    pub fn cancelled(&self) -> bool {
        self.control.lock().unwrap().cancelled
    }

    pub fn cancel(&self) {
        let mut control = self.control.lock().unwrap();
        control.cancelled = true;
        if let Some(handle) = control.active.take() {
            handle.cancel();
        }
    }

    pub fn execute(&self, session: &mut Session) -> Answer {
        if self.cancelled() {
            return Err(CANCELLED);
        }
        let d = &self.doc;
        let command = match self.task {
            Task::Hover(pos) => return Ok(views::hover(d, pos).unwrap_or(Value::Null)),
            Task::Tokens => return views::tokens(d).ok_or((-32603, "Source tokens unavailable")),
            Task::Format => "format",
            Task::Check => "verify",
        };
        let params = Params {
            source: Some(d.source.clone()),
            unit: Some(d.unit.clone()),
            revision: Some(d.revision.clone()),
            snapshot: Some(d.snapshot.clone()),
            ..Default::default()
        };
        let mut call = Call {
            version: 2,
            command: command.into(),
            ..Default::default()
        };
        // Keep syntax recovery independent of Lean. For proof operations
        // register the live child before any exchange can block.
        let response = (|| {
            session.acquire(&mut call, &params, None)?;
            if parser::parse(&d.source, "document").is_ok_and(|t| t.complete) {
                let handle = session.worker()?.cancellation();
                let mut control = self.control.lock().unwrap();
                if control.cancelled {
                    return Err(super::super::Fault::unavailable(
                        "cancelled",
                        "Request cancelled",
                    ));
                }
                control.active = Some(handle);
            }
            session.process(&mut call, &params, None)
        })();
        let reply = session.reply(&call, response);
        let cancelled = {
            let mut control = self.control.lock().unwrap();
            control.active = None;
            control.cancelled
        };
        if cancelled {
            session.worker.take();
            return Err(CANCELLED);
        }
        if reply["snapshot"] != d.snapshot || reply["revisions"][&d.unit] != d.revision {
            return Err(MODIFIED);
        }
        if self.task == Task::Check {
            Ok(views::diagnostics(d, &reply))
        } else {
            views::formatting(d, &reply).ok_or((-32803, "Formatting failed the manuscript checks"))
        }
    }
}
