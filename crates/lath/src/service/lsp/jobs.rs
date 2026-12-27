//! One serial service session. A cancellation handle is attached only during
//! this job, so a late cancellation cannot revoke a subsequent request.
use super::{
    super::{Call, Params, Session},
    quickfix,
    text::Document,
    views,
};
use crate::{parser, worker::Cancellation};
use serde_json::Value;
use std::sync::{Arc, Mutex};

#[derive(Clone, PartialEq)]
pub(super) enum Task {
    Check,
    Impact,
    Preview,
    Hover(usize),
    Definition(usize),
    References(usize, bool),
    Tokens,
    Format,
    Actions([usize; 2]),
    Resolve(Arc<Value>),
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

    fn check_project(&self, project: &super::Project, session: &mut Session) -> Answer {
        const UNAVAILABLE: (i32, &str) = (-32803, "Project verification is unavailable");
        if !project.current() {
            return Err(MODIFIED);
        }
        let result = (|| {
            let worker = session.worker().map_err(|_| UNAVAILABLE)?;
            {
                let mut control = self.control.lock().unwrap();
                if control.cancelled {
                    return Err(CANCELLED);
                }
                control.active = Some(worker.cancellation());
            }
            project.assess(&self.doc, worker, matches!(self.task, Task::Preview))
        })();
        let cancelled = {
            let mut control = self.control.lock().unwrap();
            control.active = None;
            control.cancelled
        };
        let live = session
            .worker
            .as_mut()
            .is_some_and(|lease| std::mem::take(&mut lease.used) && lease.check().is_ok());
        if cancelled || !live {
            session.worker.take();
            return Err(if cancelled { CANCELLED } else { UNAVAILABLE });
        }
        result
    }

    pub fn execute(&self, session: &mut Session) -> Answer {
        if self.cancelled() {
            return Err(CANCELLED);
        }
        let d = &self.doc;
        if let Some(project) = &d.project {
            match self.task {
                Task::Check => return Ok(project.diagnostics(d)),
                Task::Impact | Task::Preview => return self.check_project(project, session),
                Task::Tokens => {
                    return views::tokens(d).ok_or((-32603, "Source tokens unavailable"))
                }
                _ => (),
            }
            let project = project
                .index()
                .map_err(|_| (-32803, "The project cannot be linked"))?;
            return match self.task {
                Task::Definition(pos) => Ok(project.definition(&d.uri, pos).unwrap_or(Value::Null)),
                Task::References(pos, include) => project
                    .references(&d.uri, pos, include)
                    .ok_or((-32603, "Invalid project reference span")),
                Task::Hover(pos) => Ok(project.hover(d, pos).unwrap_or(Value::Null)),
                _ => Err((-32601, "Method not found")),
            };
        }
        let command = match &self.task {
            Task::Impact | Task::Preview | Task::Definition(_) | Task::References(..) => {
                return Err((-32601, "Method not found"))
            }
            Task::Hover(pos) => return Ok(views::hover(d, *pos).unwrap_or(Value::Null)),
            Task::Tokens => return views::tokens(d).ok_or((-32603, "Source tokens unavailable")),
            Task::Format => "format",
            Task::Check => "verify",
            Task::Actions(_) => "search",
            Task::Resolve(_) => "prove",
        };
        let mut params = Params {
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
        if let Task::Actions(range) = &self.task {
            session
                .acquire(&mut call, &params, None)
                .map_err(|_| MODIFIED)?;
            return quickfix::list(d, *range, &mut call);
        }
        if let Task::Resolve(action) = &self.task {
            let key = &action["data"];
            params.declaration = key["declaration"].as_str().map(str::to_owned);
            params.step = key["step"].as_str().map(str::to_owned);
            params.candidate_id = key["candidateId"].as_str().map(str::to_owned);
        }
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
        if let Task::Resolve(action) = &self.task {
            return quickfix::resolve(d, &call, action, &reply);
        }
        if self.task == Task::Check {
            Ok(views::diagnostics(d, &reply))
        } else {
            views::formatting(d, &reply).ok_or((-32803, "Formatting failed the manuscript checks"))
        }
    }
}
