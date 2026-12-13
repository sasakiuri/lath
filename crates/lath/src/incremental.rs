//! Conservative in-process incremental checking on the pinned Linux profile.
//! An input consists of independent editor buffers or one linked graph.
//! On-disk projects always use the locked package service.

mod graph;
mod proof;
#[cfg(test)]
mod tests;
mod ticket;

use crate::{
    derive,
    package_environment::{self, Attestation},
    packages,
    settings::{sha256, Settings},
    worker::Worker,
    Error,
};
use proof::Entry;
use serde::Serialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    time::Duration,
};
pub use ticket::Ticket;

const TOOLCHAIN: &str = include_str!("../../../lean-toolchain");
const ENVIRONMENT: &str = "incremental.environment";
const CLOSED: &str = "incremental.closed";

fn digest(value: &impl Serialize) -> String {
    sha256(&serde_json::to_vec(value).expect("serializable internal record"))
}

/// An immutable borrow of all current buffers is the input to one check.
/// Files are relative editor identities. This type never discovers or opens
/// a host path. Use Session::project for a package on disk.
#[derive(Clone, Serialize)]
pub struct Snapshot {
    pub schema: u16,
    pub project: String,
    pub sources: BTreeMap<String, String>,
    pub budget: u16,
    pub policy: Vec<String>,
    pub toolchain: String,
}

impl Snapshot {
    pub fn new(project: &str, sources: BTreeMap<String, String>, budget: u16) -> Self {
        Self {
            schema: 1,
            project: project.into(),
            sources,
            budget,
            policy: Settings::default().foundation.map(str::to_owned).into(),
            toolchain: TOOLCHAIN.trim().to_owned(),
        }
    }

    fn revisions(&self) -> BTreeMap<String, String> {
        self.sources
            .iter()
            .map(|(name, s)| (name.clone(), sha256(s.as_bytes())))
            .collect()
    }

    fn gate(&self) -> Result<(), (&'static str, &'static str)> {
        if self.schema != 1 {
            return Err(("unavailable", "incremental.schema"));
        }
        if self.project.trim().is_empty()
            || self.project.len() > 4096
            || self.project.contains('\0')
        {
            return Err(("rejected", "incremental.project"));
        }
        if self.toolchain != TOOLCHAIN.trim() {
            return Err(("unavailable", "incremental.toolchain"));
        }
        if self.policy != Settings::default().foundation {
            return Err(("rejected", "incremental.policy"));
        }
        if self.budget > 4096 {
            return Err(("rejected", "incremental.budget"));
        }
        Ok(())
    }

    fn scope(&self, environment: &Value, mode: &str) -> Value {
        json!({"schema":self.schema,"project":self.project,"policy":self.policy,
            "toolchain":self.toolchain,"budget":self.budget,"environment":environment,"mode":mode})
    }
}

fn environment(attested: &Attestation, timeout: Duration) -> Result<Value, Error> {
    let mut pins = package_environment::pins()?;
    pins["searchSha256"] = json!(attested.search_digest());
    pins["settings"] = json!(Settings::default());
    pins["timeoutMillis"] = json!(timeout.as_millis());
    pins["timeoutNs"] = json!(timeout.as_nanos());
    pins["grammarSha256"] = json!(sha256(include_bytes!(
        "../../../docs/specification/grammar.toml"
    )));
    pins["operatorsSha256"] = json!(sha256(include_bytes!(
        "../../../docs/specification/catalog.md"
    )));
    pins["indexSha256"] = json!(sha256(include_bytes!(
        "../../../docs/specification/theorem-index.json"
    )));
    Ok(pins)
}

#[derive(Default)]
struct Cache {
    paths: BTreeSet<String>,
    documents: BTreeMap<String, Entry>,
    linked: Option<Entry>,
}

struct Update {
    report: Value,
    next: Cache,
}

impl Update {
    fn new(input: &Snapshot, env: &Value, generation: u64) -> Self {
        let mut inputs = input.scope(env, "invalid");
        inputs["revisions"] = json!(input.revisions());
        let mut report = json!({"version":1,"generation":generation,"project":input.project,
            "state":"unavailable","verified":false,"diagnostics":[],"documents":[],
            "reused":[],"invalidated":[],"graph":null});
        report["inputs"] = inputs;
        Self {
            report,
            next: Cache {
                paths: input.sources.keys().cloned().collect(),
                ..Cache::default()
            },
        }
    }

    fn fail(&mut self, state: &str, diagnostic: Value) {
        self.report["state"] = json!(state);
        self.report["verified"] = json!(false);
        self.report["diagnostics"] = json!([diagnostic]);
        self.report["documents"] = json!([]);
        self.report["reused"] = json!([]);
        self.report["graph"] = Value::Null;
        self.next.documents.clear();
        self.next.linked = None;
    }

    fn error(&mut self, e: Error) {
        let (code, item) = e
            .message
            .split_once(": ")
            .unwrap_or(("incremental.input", ""));
        let path = item
            .split_ascii_whitespace()
            .next()
            .filter(|s| s.ends_with(".lath"));
        let state = if code == "incremental.paper" {
            "incomplete"
        } else if matches!(code, "package.changed" | "package.environment") {
            "unavailable"
        } else {
            "rejected"
        };
        self.fail(
            state,
            json!({"code":code,"path":path,"offset":e.offset,"message":e.message}),
        );
    }

    fn stamp(&mut self) {
        self.report["fingerprint"] = json!(digest(&self.report["inputs"]));
    }

    fn finish(mut self, prior: &Cache) -> (Value, Cache) {
        self.stamp();
        let reused = self.report["reused"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .collect::<BTreeSet<_>>();
        let removed = prior
            .paths
            .iter()
            .filter(|p| !reused.contains(p.as_str()))
            .collect::<Vec<_>>();
        self.report["invalidated"] = json!(removed);
        (self.report, self.next)
    }

    fn linked(&mut self, graph: Value, reused: bool) {
        let input = digest(&self.report["inputs"]);
        if reused {
            self.report["reused"] = json!(self.next.paths)
        }
        self.report["state"] = json!("incomplete");
        self.report["diagnostics"] = json!([{"code":"incremental.link_only","path":null}]);
        self.report["documents"] = Value::Array(graph::documents(&graph, &input));
        self.next.linked = Entry::graph(&input, &graph);
        self.report["graph"] = graph;
    }

    fn standalone(
        &mut self,
        input: &Snapshot,
        worker: &mut Worker,
        prior: &mut Cache,
        ticket: &Ticket,
    ) {
        let scope = digest(&input.scope(&self.report["inputs"]["environment"], "standalone"));
        let mut docs = Vec::new();
        let mut diagnostics = vec![];
        let mut reused = vec![];
        let mut state = "verified";
        let mut remaining = proof::EVIDENCE_LIMIT;
        for (path, source) in &input.sources {
            if !ticket.running() {
                return;
            }
            // No sibling is visible to a standalone buffer. Its entire source
            // is the search context, including failed lookups and unused names.
            let key = digest(&(&scope, path, &self.report["inputs"]["revisions"][path]));
            let saved = prior.documents.remove(path);
            let hit = saved.as_ref().and_then(|entry| entry.get(&key));
            let row = match hit {
                Some(cached) => {
                    reused.push(path);
                    cached.clone()
                }
                None => proof::document(
                    path,
                    source,
                    &key,
                    derive::verify(worker, source, path, input.budget),
                ),
            };
            let Some(left) = proof::remaining(&row, remaining) else {
                self.fail(
                    "unavailable",
                    json!({"code":"incremental.limit","path":path}),
                );
                return;
            };
            remaining = left;
            match row["state"].as_str() {
                Some("verified") => {
                    let entry = if hit.is_some() {
                        saved
                    } else {
                        Entry::document(&key, &row)
                    };
                    let Some(entry) = entry else {
                        self.fail(
                            "unavailable",
                            json!({"code":"incremental.evidence","path":path}),
                        );
                        return;
                    };
                    self.next.documents.insert(path.clone(), entry);
                }
                Some("rejected") => state = "rejected",
                Some("incomplete") if state == "verified" => state = "incomplete",
                Some("incomplete") => (),
                _ => {
                    self.fail("unavailable",json!({"code":"incremental.unavailable","path":path,"cause":row["diagnostics"]}));
                    return;
                }
            }
            for diagnostic in row["diagnostics"].as_array().into_iter().flatten() {
                let mut issue = diagnostic.clone();
                issue["path"] = json!(path);
                diagnostics.push(issue);
            }
            docs.push(row);
        }
        self.report["state"] = json!(state);
        self.report["verified"] = json!(state == "verified" && !docs.is_empty());
        self.report["diagnostics"] = Value::Array(diagnostics);
        self.report["documents"] = Value::Array(docs);
        self.report["reused"] = json!(reused);
    }

    fn check(&mut self, input: &Snapshot, worker: &mut Worker, prior: &mut Cache, ticket: &Ticket) {
        if let Err((state, code)) = input.gate() {
            self.fail(state, json!({"code":code,"path":null}));
            return;
        }
        match graph::mode(input) {
            Err(e) => self.error(e),
            Ok(mode) => {
                self.report["inputs"]["mode"] = json!(mode);
                if mode == "standalone" {
                    self.standalone(input, worker, prior, ticket);
                } else {
                    let key = digest(&self.report["inputs"]);
                    if let Some(cached) = prior.linked.as_ref().and_then(|record| record.get(&key))
                    {
                        self.linked(cached.clone(), true)
                    } else {
                        match graph::link(input) {
                            Ok(result) => self.linked(result, false),
                            Err(e) => self.error(e),
                        }
                    }
                }
            }
        }
    }
}

/// A private cache belongs to a single authenticated operating environment.
/// No caller-supplied result, graph, verification bit or cached JSON is read.
pub struct Session {
    worker: Worker,
    guard: Attestation,
    environment: Value,
    timeout: Duration,
    current: Option<Ticket>,
    generation: u64,
    cache: Cache,
    closed: bool,
}

impl Session {
    pub fn start(timeout: Duration) -> Result<Self, Error> {
        let guard = Attestation::capture()?;
        let worker = Worker::start_attested(timeout, &guard)
            .map_err(|e| Error::new(0, format!("{}: {}", e.code, e.message)))?;
        let environment = environment(&guard, timeout)?;
        guard.check()?;
        Ok(Self {
            worker,
            guard,
            environment,
            timeout,
            current: None,
            generation: 0,
            cache: Cache::default(),
            closed: false,
        })
    }

    pub fn shutdown(&mut self) {
        self.closed = true;
        if let Some(ticket) = &self.current {
            ticket.supersede()
        }
        self.worker.close();
        self.cache = Cache::default();
    }

    /// Issue a new revision even when the caller returns to the same bytes.
    pub fn begin(&mut self, input: &Snapshot) -> Ticket {
        if let Some(prior) = &self.current {
            if !prior.published() {
                prior.supersede();
                self.cache = Cache::default();
            }
        }
        if let Some(next) = self.generation.checked_add(1) {
            self.generation = next;
        } else {
            self.shutdown();
        }
        let ticket = Ticket::new(self.generation, digest(input));
        self.current = Some(ticket.clone());
        ticket
    }

    pub fn check(&mut self, input: &Snapshot) -> Value {
        let ticket = self.begin(input);
        self.check_at(input, &ticket)
    }

    pub fn check_at(&mut self, input: &Snapshot, ticket: &Ticket) -> Value {
        self.run(input, ticket, false, None)
    }

    /// Discard any prior cache and execute every stage serially without reuse.
    pub fn clean(&mut self, input: &Snapshot) -> Value {
        let ticket = self.begin(input);
        self.run(input, &ticket, true, None)
    }

    /// A locked graph is an input to later proof verification. Even a fully
    /// linked package has no kernel verdict in this service.
    pub fn project(&mut self, root: &Path, budget: u16) -> Value {
        self.disk(root, budget, false)
    }

    pub fn clean_project(&mut self, root: &Path, budget: u16) -> Value {
        self.disk(root, budget, true)
    }

    fn disk(&mut self, root: &Path, budget: u16, clean: bool) -> Value {
        use std::os::unix::ffi::OsStrExt;
        let project = sha256(root.as_os_str().as_bytes());
        let input = Snapshot::new(&project, BTreeMap::new(), budget);
        let ticket = self.begin(&input);
        let mut report = self.run(&input, &ticket, clean, Some(root));
        // A failed discovery or an aborted request has no authenticated disk
        // snapshot. The empty editor inventory above is never its identity.
        if !report["inputs"]["snapshot"].is_string()
            || !report["inputs"]["lockSha256"].is_string()
            || report["graph"]["proofState"] != "unchecked"
        {
            report["fingerprint"] = Value::Null;
            report["project"] = Value::Null;
            report["inputs"]["project"] = Value::Null;
        }
        report
    }

    fn run(
        &mut self,
        input: &Snapshot,
        ticket: &Ticket,
        clean: bool,
        root: Option<&Path>,
    ) -> Value {
        let abort = |env: &Value, code: &str| {
            let mut update = Update::new(input, env, ticket.generation);
            update.fail("unavailable", json!({"code":code,"path":null}));
            update.finish(&Cache::default()).0
        };
        if self.closed {
            return abort(&self.environment, CLOSED);
        }
        if !ticket.current(self.current.as_ref()) {
            return abort(&self.environment, ticket::STALE);
        }
        if !ticket.matches(&digest(input)) {
            // A revision cannot be submitted with different bytes and then
            // resurrected by restoring the original source.
            ticket.supersede();
            self.cache = Cache::default();
            return abort(&self.environment, ticket::STALE);
        }
        // A broken, revoked or replaced session cannot carry an old entry.
        if !self.worker.live(&self.guard.executable()) {
            self.cache = Cache::default();
            self.worker.close();
            let Ok(new) = Self::start(self.timeout) else {
                ticket.supersede();
                return abort(&self.environment, ENVIRONMENT);
            };
            self.guard = new.guard;
            self.environment = new.environment;
            self.worker = new.worker;
        }
        if let Err(code) = ticket.start(Some(self.worker.cancellation())) {
            self.cache = Cache::default();
            return abort(&self.environment, code);
        }
        let mut prior = std::mem::take(&mut self.cache);
        if clean {
            prior = Cache::default()
        }
        let mut update = Update::new(input, &self.environment, ticket.generation);
        if self.guard.check().is_err() || !self.worker.live(&self.guard.executable()) {
            let cause = ticket.publish().err().unwrap_or(ENVIRONMENT);
            self.worker.close();
            return abort(&self.environment, cause);
        }
        if let Some(root) = root {
            update.report["inputs"]["mode"] = json!("package");
            // Capture and validate all manifests, source files, pins and locks
            // on every disk check. Never fall back to a standalone document.
            match packages::resolve(root, Some(root), Some(input.budget)) {
                Ok(linked)
                    if linked["lockSha256"].is_string() && linked["manifestSha256"].is_string() =>
                {
                    // Keep the host path private to the ticket. Bind all
                    // public identities before computing module fingerprints.
                    update.report["project"] = linked["manifestSha256"].clone();
                    update.report["inputs"]["project"] = linked["manifestSha256"].clone();
                    update.report["inputs"]["revisions"] = linked["revisions"].clone();
                    update.report["inputs"]["snapshot"] = linked["snapshot"].clone();
                    update.report["inputs"]["lockSha256"] = linked["lockSha256"].clone();
                    update.next.paths = linked["revisions"]
                        .as_object()
                        .unwrap()
                        .keys()
                        .cloned()
                        .collect();
                    update.linked(linked, false);
                }
                Ok(_) => update.fail("rejected", json!({"code":"package.manifest","path":null})),
                Err(e) => update.error(e),
            }
        } else {
            update.check(input, &mut self.worker, &mut prior, ticket);
        }
        let (report, cache) = update.finish(&prior);
        let healthy = self.guard.check().is_ok() && self.worker.live(&self.guard.executable());
        if let Err(code) = ticket.publish() {
            self.worker.close();
            return abort(&self.environment, code);
        }
        if !healthy {
            self.worker.close();
            return abort(&self.environment, ENVIRONMENT);
        }
        if !clean {
            self.cache = cache
        }
        report
    }
}
