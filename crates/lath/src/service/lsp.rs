//! The coordinator owns all open buffers and stdout. Only a single worker
//! runs the proof service. A pending edit, close or cancellation can retire
//! its result even after verification has finished.
mod jobs;
mod project;
mod quickfix;
mod rpc;
mod text;
mod views;

use super::Session;
use jobs::{Answer, Job, Task, CANCELLED, MODIFIED};
use project::Project;
use rpc::{error, notify, response};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, VecDeque},
    io,
    sync::{mpsc, Arc},
    thread,
};
use text::Document;

const STATUS: &str = "$/lath/status";
const PUBLISH: &str = "textDocument/publishDiagnostics";
const INVALID: i32 = -32602;

enum Event {
    Incoming(Value),
    Finished(Answer),
    End(u8),
}

struct Buffer {
    version: i32,
    // After a failed incremental update the previous source cannot be
    // silently reused. Only a full update or close can restore the buffer.
    current: Option<Arc<Document>>,
}

#[derive(Default)]
struct Server {
    dev: bool,
    project: Option<Arc<Project>>,
    initialized: bool,
    shutdown: bool,
    exit: Option<u8>,
    generation: u64,
    buffers: BTreeMap<String, Buffer>,
    queue: VecDeque<Job>,
    active: Option<Job>,
    output: Vec<Value>,
}

fn preview_status(doc: &Document, request: &Value, state: &str) -> Value {
    let mut status = doc.status(state);
    status["request"] = request.clone();
    notify("$/lath/previewStatus", status)
}

fn capabilities(project: bool, dev: bool) -> Value {
    let mut info = json!({
        "serverInfo":{"name":"Lath","version":env!("CARGO_PKG_VERSION")},
        "capabilities":{
            "positionEncoding":"utf-16",
            "textDocumentSync":{"openClose":true,"change":2},
            "hoverProvider":true,
            "codeActionProvider":{"codeActionKinds":["quickfix"],"resolveProvider":true},
            "semanticTokensProvider":{"full":true,"legend":{"tokenTypes":views::LEGEND,"tokenModifiers":[]}},
            "documentFormattingProvider":true
        }
    });
    if project {
        let capabilities = info["capabilities"].as_object_mut().unwrap();
        capabilities.remove("codeActionProvider");
        capabilities.remove("documentFormattingProvider");
        let mut experimental = json!({"lathProofImpact":true});
        if dev {
            experimental["lathPreview"] = json!(1);
        }
        capabilities.insert("experimental".into(), experimental);
        capabilities.insert("definitionProvider".into(), json!(true));
        capabilities.insert("referencesProvider".into(), json!(true));
    }
    info
}

fn version(td: &Value) -> Option<i32> {
    td["version"].as_i64()?.try_into().ok()
}

impl Server {
    fn reject(&mut self, id: Option<&Value>, code: i32, message: &str) {
        self.output.push(match id {
            Some(id) => error(id, code, message),
            None => notify("window/logMessage", json!({"type":1,"message":message})),
        });
    }

    fn invalidate(&mut self, selected: impl Fn(&Job) -> bool, (code, message): (i32, &str)) {
        let mut retire = |job: &Job| {
            if !job.cancelled() && selected(job) {
                job.cancel();
                if let Some(id) = &job.id {
                    if matches!(job.task, Task::Preview) {
                        self.output
                            .push(preview_status(&job.doc, id, "unavailable"));
                    }
                    self.output.push(error(id, code, message));
                }
                true
            } else {
                false
            }
        };
        if let Some(job) = &self.active {
            retire(job);
        }
        self.queue.retain(|job| !retire(job));
    }

    fn schedule(&mut self, doc: Arc<Document>) {
        for state in ["unchecked", "checking"] {
            self.output.push(notify(STATUS, doc.status(state)));
        }
        self.queue.push_back(Job::new(Task::Check, doc, None));
    }

    // An edit to an import can change the meaning of every open file.
    // Rebind peers even when their own bytes and LSP versions stay fixed.
    fn refresh(&mut self, except: &str) -> Result<(), &'static str> {
        self.invalidate(|_| true, MODIFIED);
        let mut ready = Vec::new();
        let blocked = self.buffers.values().any(|b| b.current.is_none());
        for (uri, buffer) in &mut self.buffers {
            if uri == except {
                continue;
            }
            let Some(old) = &buffer.current else { continue };
            if blocked {
                let mut state = old.status("unavailable");
                state["snapshot"] = Value::Null;
                state["identityReason"] = json!("An open project buffer is unavailable");
                self.output.push(notify(STATUS, state.clone()));
                state["diagnostics"] = json!([]);
                self.output.push(notify(PUBLISH, state));
                continue;
            }
            let doc = Arc::new(Document::new(
                uri,
                old.version,
                self.generation,
                old.source.clone(),
                self.project.clone(),
            )?);
            buffer.current = Some(doc.clone());
            ready.push(doc);
        }
        for doc in ready {
            self.schedule(doc);
        }
        Ok(())
    }

    fn changed(
        &mut self,
        uri: &str,
        next: i32,
        source: Result<String, &'static str>,
    ) -> Result<(), &'static str> {
        self.invalidate(|job| job.doc.uri == uri, MODIFIED);
        let buffer = Buffer {
            version: next,
            current: None,
        };
        let restored = self
            .buffers
            .insert(uri.to_owned(), buffer)
            .is_some_and(|prior| prior.current.is_none());
        self.generation = self
            .generation
            .checked_add(1)
            .ok_or("Document counter exhausted")?;
        let mut refresh = false;
        let doc = source.and_then(|source| {
            if let Some(project) = &self.project {
                let updated = project.update(uri, Some(&source))?;
                refresh = restored || !Arc::ptr_eq(project, &updated);
                self.project = Some(updated);
            }
            Document::new(uri, next, self.generation, source, self.project.clone())
        });
        let doc = match doc {
            Ok(doc) => Arc::new(doc),
            Err(message) => {
                if let Some(project) = &self.project {
                    self.project = Some(project.update(uri, None)?);
                    self.refresh(uri)?;
                }
                let mut state = json!({"uri":uri,"version":next,"state":"unavailable",
                    "verified":false,"revision":null,"snapshot":null,"identityReason":message});
                self.output.push(notify(STATUS, state.clone()));
                state["diagnostics"] = json!([]);
                self.output.push(notify(PUBLISH, state));
                return Err(message);
            }
        };
        self.buffers.get_mut(uri).unwrap().current = Some(doc.clone());
        if self.project.is_some() && self.buffers.values().any(|b| b.current.is_none()) {
            return self.refresh("");
        }
        if refresh {
            self.refresh(uri)?;
        }
        self.schedule(doc);
        Ok(())
    }

    fn update(&mut self, method: &str, p: &Value) -> Result<(), &'static str> {
        let td = &p["textDocument"];
        let uri = td["uri"]
            .as_str()
            .filter(|s| !s.is_empty() && s.len() <= 8192)
            .ok_or("Invalid URI")?;
        if self.project.as_ref().is_some_and(|p| !p.contains(uri)) {
            return Err("URI is outside the locked project");
        }
        let existing = self.buffers.get(uri);
        match method {
            "textDocument/didOpen" => {
                if existing.is_some() {
                    return Err("Document already open");
                }
                if self.buffers.len() >= 128 {
                    return Err("Too many open documents");
                }
                if td["languageId"] != "lath" {
                    return Err("Expected languageId lath");
                }
                let version = version(td).ok_or("Missing document version")?;
                let source = td["text"].as_str().ok_or("Missing document text")?;
                self.changed(uri, version, Ok(source.into()))
            }
            "textDocument/didChange" => {
                let old = existing.ok_or("Document is not open")?;
                let Some(next) = version(td) else {
                    // No ordering is possible. Retire the current buffer and
                    // keep only the last known version as a lower bound.
                    return self.changed(
                        uri,
                        old.version,
                        Err("Missing or invalid document version. Send a newer full document."),
                    );
                };
                if next <= old.version {
                    return Err("Stale document version");
                }
                let source = text::change(
                    old.current.as_ref().map(|d| d.source.as_str()),
                    &p["contentChanges"],
                );
                self.changed(
                    uri,
                    next,
                    source.ok_or("Invalid UTF-16 edits. Send the full document to resynchronize."),
                )
            }
            "textDocument/didClose" => {
                let closed = self.buffers.remove(uri).ok_or("Document is not open")?;
                self.invalidate(|job| job.doc.uri == uri, MODIFIED);
                let restored = closed.current.is_none();
                let mut state = closed.current.map_or_else(
                    || {
                        json!({"uri":uri,"version":closed.version,"state":"closed","verified":false,
                        "revision":null,"snapshot":null})
                    },
                    |doc| doc.status("closed"),
                );
                state["diagnostics"] = json!([]);
                self.output.push(notify(PUBLISH, state));
                if let Some(project) = &self.project {
                    let updated = project.update(uri, None)?;
                    if restored || !Arc::ptr_eq(project, &updated) {
                        self.project = Some(updated);
                        self.refresh(uri)?;
                    }
                }
                Ok(())
            }
            _ => unreachable!(),
        }
    }

    fn request(&mut self, method: &str, id: &Value, p: &Value) -> Result<(), (i32, &'static str)> {
        match method {
            "textDocument/hover" | "textDocument/semanticTokens/full" => (),
            "lath/preview" if self.dev && self.project.is_some() => (),
            "textDocument/definition" | "textDocument/references" | "lath/proofImpact"
                if self.project.is_some() => {}
            "textDocument/formatting" | "textDocument/codeAction" | "codeAction/resolve"
                if self.project.is_none() => {}
            _ => return Err((-32601, "Method not found")),
        }
        if self.project.is_some() && self.buffers.values().any(|b| b.current.is_none()) {
            return Err(MODIFIED);
        }
        let resolving = method == "codeAction/resolve";
        let identity = if resolving { &p["data"] } else { p };
        let td = &identity["textDocument"];
        let uri = td["uri"]
            .as_str()
            .ok_or((INVALID, "Missing document URI"))?;
        let buffer = self.buffers.get(uri).ok_or(if resolving {
            MODIFIED
        } else {
            (INVALID, "Document is not open")
        })?;
        let doc = buffer.current.as_ref().ok_or(MODIFIED)?;
        if td.get("version").is_some() && version(td) != Some(doc.version)
            || identity.get("revision").is_some_and(|r| r != &doc.revision)
            || identity.get("snapshot").is_some_and(|s| s != &doc.snapshot)
        {
            return Err(MODIFIED);
        }
        if self.queue.len() >= 256 {
            return Err((-32803, "Too many pending requests"));
        }
        let position = || {
            doc.lines
                .offset(&doc.source, &p["position"])
                .ok_or((INVALID, "Invalid UTF-16 position"))
        };
        let task = match method {
            "textDocument/hover" => Task::Hover(position()?),
            "lath/proofImpact" => Task::Impact,
            "lath/preview" => {
                if p.as_object().is_none_or(|o| o.len() != 3)
                    || td.as_object().is_none_or(|o| o.len() != 2)
                    || version(td).is_none()
                    || !p["revision"].is_string()
                    || !p["snapshot"].is_string()
                {
                    return Err((
                        INVALID,
                        "Expected just the document, version, revision and snapshot",
                    ));
                }
                for state in ["unchecked", "checking"] {
                    self.output.push(preview_status(doc, id, state));
                }
                Task::Preview
            }
            "textDocument/definition" => Task::Definition(position()?),
            "textDocument/references" => Task::References(
                position()?,
                p["context"]["includeDeclaration"]
                    .as_bool()
                    .ok_or((INVALID, "Expected includeDeclaration"))?,
            ),
            "textDocument/semanticTokens/full" => Task::Tokens,
            "textDocument/codeAction" => {
                let Some(range) = quickfix::request(doc, p)? else {
                    self.output.push(response(id, json!([])));
                    return Ok(());
                };
                Task::Actions(range)
            }
            "codeAction/resolve" => {
                quickfix::validate(doc, p)?;
                Task::Resolve(Arc::new(p.clone()))
            }
            _ => {
                let options = &p["options"];
                if !options["insertSpaces"].is_boolean()
                    || !options["tabSize"]
                        .as_u64()
                        .is_some_and(|n| (1..=i32::MAX as u64).contains(&n))
                {
                    return Err((INVALID, "Invalid formatting options"));
                }
                Task::Format
            }
        };
        self.queue
            .push_back(Job::new(task, doc.clone(), Some(id.clone())));
        Ok(())
    }

    fn receive(&mut self, message: Value) {
        if message.is_null() {
            self.reject(Some(&Value::Null), -32700, "Parse error");
            return;
        }
        let id = message.get("id");
        let method = message["method"].as_str().unwrap_or("");
        let params = &message["params"];
        if message["jsonrpc"] != "2.0"
            || method.is_empty()
            || id.is_some_and(|id| !rpc::valid_id(id))
            || message.get("result").is_some()
            || message.get("error").is_some()
        {
            self.reject(Some(&Value::Null), -32600, "Invalid request");
            return;
        }
        if method == "exit" && id.is_none() {
            self.exit = Some(u8::from(!self.shutdown));
            return;
        }
        if self.shutdown {
            if id.is_some() {
                self.reject(id, -32600, "Server has shut down");
            }
            return;
        }
        if !self.initialized {
            if let Some(id) = id {
                if method != "initialize" {
                    self.reject(Some(id), -32002, "Server not initialized");
                } else if !params.is_object()
                    || params.get("capabilities").is_some_and(|c| !c.is_object())
                {
                    self.reject(Some(id), INVALID, "Invalid initialization parameters");
                } else {
                    self.initialized = true;
                    self.output
                        .push(response(id, capabilities(self.project.is_some(), self.dev)));
                }
            }
            return;
        }
        if let Some(id) = id {
            if self
                .queue
                .iter()
                .chain(&self.active)
                .any(|job| job.id.as_ref() == Some(id) && !job.cancelled())
            {
                self.reject(Some(&Value::Null), -32600, "Request ID already pending");
            } else if method == "shutdown" {
                self.shutdown = true;
                self.invalidate(|_| true, CANCELLED);
                self.output.push(response(id, Value::Null));
            } else if method == "initialize" {
                self.reject(Some(id), -32600, "Server already initialized");
            } else if let Err((code, msg)) = self.request(method, id, params) {
                self.reject(Some(id), code, msg);
            }
        } else {
            match method {
                "textDocument/didOpen" | "textDocument/didChange" | "textDocument/didClose" => {
                    if let Err(message) = self.update(method, params) {
                        self.reject(None, INVALID, message);
                    }
                }
                "$/cancelRequest" if rpc::valid_id(&params["id"]) => {
                    self.invalidate(|job| job.id.as_ref() == Some(&params["id"]), CANCELLED);
                }
                _ => (), // initialized, client telemetry and unknown notifications
            }
        }
    }

    fn finish(&mut self, answer: Answer) {
        let job = self.active.take().expect("only active jobs can finish");
        if job.cancelled() {
            return;
        }
        let doc = &job.doc;
        // Arc identity changes on every accepted edit and reopen, including
        // an ABA edit restoring both the version and the original bytes.
        let current = self
            .buffers
            .get(&doc.uri)
            .and_then(|b| b.current.as_ref())
            .is_some_and(|other| Arc::ptr_eq(doc, other) && doc.version == other.version);
        let answer = if current && doc.current() {
            answer
        } else {
            Err(MODIFIED)
        };
        if let Some(id) = job.id {
            if matches!(job.task, Task::Preview) && answer.is_err() {
                self.output.push(preview_status(doc, &id, "unavailable"));
            }
            self.output.push(match answer {
                Ok(value) => response(&id, value),
                Err((code, msg)) => error(&id, code, msg),
            });
        } else if current {
            let params = answer.unwrap_or_else(|(_, reason)| {
                let mut state = doc.status("unavailable");
                state["diagnostics"] = json!([{"source":"lath","severity":1,"code":"edit.conflict",
                    "range":doc.range([0,0]),"message":reason}]);
                state
            });
            let mut state = doc.status(params["state"].as_str().unwrap_or("unavailable"));
            state["obligations"] = params["obligations"].clone();
            state["declarations"] = params["declarations"].clone();
            self.output.push(notify(STATUS, state));
            self.output.push(notify(PUBLISH, params));
        }
    }
}

fn serve(
    events: mpsc::Receiver<Event>,
    work: mpsc::Sender<Job>,
    project: Option<Arc<Project>>,
    dev: bool,
) -> io::Result<u8> {
    let mut server = Server::default();
    server.project = project;
    server.dev = dev;
    let mut stdout = io::stdout().lock();
    loop {
        match events.recv() {
            Ok(Event::Incoming(message)) => server.receive(message),
            Ok(Event::Finished(answer)) => server.finish(answer),
            Ok(Event::End(code)) => return Ok(code),
            Err(_) => return Ok(3),
        }
        for packet in server.output.drain(..) {
            if let Err(err) = rpc::write(&mut stdout, &packet) {
                if err.kind() != io::ErrorKind::FileTooLarge || packet.get("id").is_none() {
                    return Err(err);
                }
                rpc::write(
                    &mut stdout,
                    &error(&packet["id"], -32603, "Response exceeds the LSP limit"),
                )?;
            }
        }
        if let Some(code) = server.exit {
            return Ok(code);
        }
        if server.active.is_none() {
            if let Some(job) = server.queue.pop_front() {
                server.active = Some(job.clone());
                if work.send(job).is_err() {
                    return Ok(3);
                }
            }
        }
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        if let Some(job) = &self.active {
            job.cancel();
        }
    }
}

pub(super) fn run(args: &[String]) -> u8 {
    let dev = args.first().is_some_and(|s| s == "dev");
    let project = match args {
        [_] if !dev => None,
        [_, flag, root] if flag == "--root" => match Project::open(std::path::Path::new(root)) {
            Ok(project) => Some(Arc::new(project)),
            Err(error) => {
                eprintln!("{}", error.message);
                return 2;
            }
        },
        _ => {
            eprintln!(
                "Usage: {} {}",
                if cfg!(feature = "distribution") {
                    "lath"
                } else {
                    "lath-preview"
                },
                if dev {
                    "dev --root DIR"
                } else {
                    "lsp [--root DIR]"
                }
            );
            return 2;
        }
    };
    let (send, events) = mpsc::sync_channel(8);
    let (work, jobs) = mpsc::channel::<Job>();
    let input = send.clone();
    // Never block the coordinator in a read. A client can keep stdin open
    // after exit, so only the service thread is joined before returning.
    thread::spawn(move || {
        let mut stdin = io::stdin().lock();
        loop {
            let event = match rpc::read(&mut stdin) {
                Ok(Some(packet)) => Event::Incoming(packet),
                Ok(None) => Event::End(1),
                Err(_) => Event::End(3),
            };
            let last = matches!(event, Event::End(_));
            if input.send(event).is_err() || last {
                return;
            }
        }
    });
    let service = thread::Builder::new()
        .name("lath-proof-service".into())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || {
            let result = std::panic::catch_unwind(|| {
                let mut session = Session::default();
                for job in jobs {
                    if send
                        .send(Event::Finished(job.execute(&mut session)))
                        .is_err()
                    {
                        return;
                    }
                }
            });
            if result.is_err() {
                let _ = send.send(Event::End(3));
            }
        });
    let Ok(service) = service else { return 3 };
    let code = serve(events, work, project, dev).unwrap_or(3);
    if service.join().is_err() {
        3
    } else {
        code
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn open(server: &mut Server) {
        server.receive(notify(
            "textDocument/didOpen",
            json!({"textDocument":{
                "uri":"file:///a.lath","languageId":"lath","version":1,"text":"-- 𝔸\r\n"
            }}),
        ));
        assert_eq!(server.output[0]["params"]["state"], "unchecked");
        assert_eq!(server.output[1]["params"]["state"], "checking");
        server.output.clear();
        server.active = server.queue.pop_front();
    }

    fn request(id: &str) -> Value {
        json!({"jsonrpc":"2.0","id":id,"method":"textDocument/semanticTokens/full",
            "params":{"textDocument":{"uri":"file:///a.lath"}}})
    }

    #[test]
    fn late_replies_even_after_identical_reopen() {
        let mut server = Server::default();
        server.initialized = true;
        open(&mut server);
        let retired = server.active.as_ref().unwrap().clone();
        server.receive(request("old"));
        server.receive(notify(
            "textDocument/didClose",
            json!({"textDocument":{"uri":"file:///a.lath"}}),
        ));
        assert!(retired.cancelled());
        assert_eq!(server.output[0]["error"]["code"], -32801);
        assert_eq!(server.output[1]["params"]["diagnostics"], json!([]));
        server.output.clear();
        open(&mut server);
        let fresh = server.active.replace(retired);
        server.finish(Ok(json!({"state":"verified"})));
        assert!(server.output.is_empty());
        server.active = fresh;
        server.receive(request("change"));
        server.receive(notify(
            "textDocument/didChange",
            json!({"textDocument":{"uri":"file:///a.lath","version":2},
            "contentChanges":[{"text":"-- changed"}]}),
        ));
        assert_eq!(server.output[0]["error"]["code"], -32801);
        server.output.clear();
        server.finish(Ok(json!({"state":"verified"})));
        assert!(server.output.is_empty());
    }

    #[test]
    fn unversioned_change_retires_current_work() {
        for version in [Value::Null, json!(4.5), json!(2147483648_i64)] {
            let mut server = Server::default();
            server.initialized = true;
            open(&mut server);
            server.receive(request("pending"));
            server.receive(notify(
                "textDocument/didChange",
                json!({"textDocument":{"uri":"file:///a.lath","version":version},
                       "contentChanges":[{"text":"-- unsynchronized"}]}),
            ));
            assert!(server.active.as_ref().unwrap().cancelled());
            assert_eq!(server.output[0]["error"]["code"], -32801);
            assert_eq!(server.output[1]["params"]["state"], "unavailable");
            assert_eq!(server.output[2]["params"]["diagnostics"], json!([]));
            assert!(server.buffers["file:///a.lath"].current.is_none());
            server.output.clear();
            server.finish(Ok(json!({"state":"verified"})));
            assert!(server.output.is_empty());
            server.receive(request("stale"));
            assert_eq!(server.output[0]["error"]["code"], -32801);
        }
    }

    #[test]
    fn proof_menu_and_retired_edit() {
        let mut server = Server::default();
        server.initialized = true;
        let uri = "untitled:Main.lath";
        let source = "-- 🧮\r\nlemma keep\r\nlet P : Prop\r\nassume h : P\r\nassume k : P\r\nshow P\r\nproof\r\nby ?reason -- ?ignored\r\nend";
        server.changed(uri, 3, Ok(source.into())).unwrap();
        let check = server.queue.pop_front().unwrap();
        server.output.clear();
        let mut session = Session::default();
        let cursor = source.find("?reason").unwrap();
        let mut menu = |pos| {
            Job::new(Task::Actions([pos, pos]), check.doc.clone(), Some(json!(1)))
                .execute(&mut session)
                .unwrap()
        };
        assert_eq!(menu(source.find("?ignored").unwrap()), json!([]));
        let choices = menu(cursor + 1);
        assert!(session.worker.is_none());
        assert_eq!(choices.as_array().unwrap().len(), 2);
        assert_eq!(choices[0]["title"], "Replace ?reason with h");
        assert_eq!(choices[1]["title"], "Replace ?reason with k");
        assert_eq!(
            choices[1]["data"]["range"],
            check.doc.range([cursor, cursor + 7]).unwrap()
        );
        let resolve = json!({"jsonrpc":"2.0","id":2,"method":"codeAction/resolve",
            "params":choices[1]});
        server.receive(resolve.clone());
        server.active = server.queue.pop_front();
        let job = server.active.as_ref().unwrap().clone();
        server.receive(notify("$/cancelRequest", json!({"id":2})));
        assert!(job.cancelled());
        assert_eq!(job.execute(&mut session), Err(CANCELLED));
        server.finish(Ok(json!({"edit":{}})));
        assert_eq!(server.output.len(), 1);
        assert_eq!(server.output[0]["error"]["code"], -32800);
        server.receive(notify(
            "textDocument/didClose",
            json!({"textDocument":{"uri":uri}}),
        ));
        server.changed(uri, 3, Ok(source.into())).unwrap();
        server.output.clear();
        server.receive(resolve);
        assert_eq!(server.output[0]["error"]["code"], -32801);
        assert!(session.worker.is_none());
    }

    #[test]
    fn cancellation_is_local_to_one_job() {
        let mut server = Server::default();
        server.receive(request("early"));
        assert_eq!(server.output.pop().unwrap()["error"]["code"], -32002);
        server.receive(
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}),
        );
        assert_eq!(
            server.output.pop().unwrap()["result"]["capabilities"]["positionEncoding"],
            "utf-16"
        );
        open(&mut server);
        server.receive(request("first"));
        server.receive(request("second"));
        server.receive(notify("$/cancelRequest", json!({"id":"first"})));
        assert_eq!(server.output.pop().unwrap()["error"]["code"], -32800);
        assert_eq!(server.queue.len(), 1);
        assert!(!server.active.as_ref().unwrap().cancelled());
        server.active = server.queue.pop_front();
        server.receive(notify("$/cancelRequest", json!({"id":"second"})));
        assert_eq!(server.output.pop().unwrap()["error"]["code"], -32800);
        server.finish(Ok(json!({"data":[0,0,1,0,0]})));
        assert!(server.output.is_empty());
        server.receive(json!({"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}));
        server.receive(notify("exit", Value::Null));
        assert_eq!(server.exit, Some(0));
    }
}
