//! Compiled only in a disposable benchmark tree. Keep every boundary in order.
use std::{cell::RefCell, time::Instant};

thread_local! {
    static MARKS: RefCell<Vec<(&'static str, Instant)>> = RefCell::new(Vec::with_capacity(16));
}

pub fn mark(label: &'static str) {
    let now = Instant::now();
    MARKS.with(|marks| marks.borrow_mut().push((label, now)));
}

pub fn take() -> Vec<(&'static str, u128)> {
    MARKS.with(|marks| {
        let mut marks = marks.borrow_mut();
        let start = marks[0].1;
        marks
            .drain(..)
            .map(|(name, instant)| (name, instant.duration_since(start).as_nanos()))
            .collect()
    })
}
