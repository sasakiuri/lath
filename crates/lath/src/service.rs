//! Proof service with read-only streams and an explicit file repair operation.
//! Clients cannot supply worker code, proof evidence, premises or a verdict.

mod actions;
mod article;
mod assess;
mod choices;
mod ci;
mod cli;
mod compare;
pub(crate) mod diagnostics;
mod format;
mod inequality;
mod lint;
mod lsp;
mod repair;
mod select;
pub mod setup;
mod testing;
mod trial;
mod wire;

use crate::{
    completion, conversion, lean_import, mir,
    package_environment::Attestation,
    packages, parser,
    settings::sha256,
    worker::{Worker, WorkerError},
};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::time::Duration;
use wire::Params;

pub use cli::{apply, handles, run};
pub(crate) use repair::RepairPermit;

const LEGACY: &[&str] = &[
    "capabilities",
    "ir",
    "inspect",
    "search",
    "try",
    "verify",
    "roundtrip",
];
const METHODS: &[&str] = &[
    "check",
    "audit",
    "ci",
    "doc",
    "prove",
    "simplify",
    "import",
    "export",
    "capabilities",
    "ir",
    "inspect",
    "search",
    "explain",
    "lint",
    "test",
    "format",
    "try",
    "verify",
    "compare",
    "roundtrip",
];

#[derive(Debug)]
struct Fault {
    code: String,
    message: String,
    exit: u8,
    span: Option<[usize; 2]>,
}

impl Fault {
    fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_owned(),
            message: message.into(),
            exit: 2,
            span: None,
        }
    }

    fn unavailable(code: &str, message: impl Into<String>) -> Self {
        Self {
            exit: 3,
            ..Self::new(code, message)
        }
    }

    fn at(mut self, span: [usize; 2]) -> Self {
        self.span = Some(span);
        self
    }

    fn params(message: impl Into<String>) -> Self {
        Self::new("invalid_params", message)
    }
}

impl From<crate::Error> for Fault {
    fn from(e: crate::Error) -> Self {
        let code = e
            .message
            .split_once(':')
            .map(|(k, _)| k)
            .filter(|k| {
                [
                    "package.",
                    "module.",
                    "edit.",
                    "document.",
                    "paper.",
                    "project.",
                    "conversion.",
                    "project_conversion.",
                    "ci.",
                    "evidence.",
                    "type.",
                    "proof.",
                    "axiom.",
                    "test.",
                ]
                .iter()
                .any(|prefix| k.starts_with(prefix))
            })
            .unwrap_or("input.error");
        if matches!(
            code,
            "package.environment"
                | "paper.backend_unavailable"
                | "conversion.unavailable"
                | "ci.cancelled"
                | "edit.write"
                | "edit.recovery"
                | "edit.cancelled"
                | "edit.revoked"
        ) || code.starts_with("evidence.")
        {
            Self::unavailable(code, e.message.clone())
        } else {
            Self::new(code, e.message.clone())
        }
    }
}

impl From<WorkerError> for Fault {
    fn from(e: WorkerError) -> Self {
        Self::unavailable(e.code, e.message)
    }
}

#[derive(Default)]
struct Call {
    id: Value,
    command: String,
    version: u8,
    unit: String,
    source: String,
    receipt: Value,
    candidate_id: Option<String>,
    ci_requested: bool,
    // Only the local doc launcher selects a second output format.
    html: bool,
    interrupts: Option<repair::Interrupts>,
}

// An attestation and its original child live and expire together. Replacing
// one during a request would mix evidence from different environments.
struct Lease {
    guard: Attestation,
    worker: Worker,
    used: bool,
}

impl Lease {
    fn check(&self) -> Result<(), Fault> {
        self.guard.check()?;
        if self.worker.live(&self.guard.executable()) {
            Ok(())
        } else {
            Err(Fault::unavailable(
                "evidence.revoked",
                "The attested Lean session is no longer live",
            ))
        }
    }
}

// Only the trusted process launcher can choose the root. An editor or agent
// sending a source string alone never selects a host filesystem path.
pub struct Session {
    timeout: Duration,
    root: Option<PathBuf>,
    worker: Option<Lease>,
    protocol: Option<u8>,
}

impl Default for Session {
    fn default() -> Self {
        Self {
            timeout: Duration::from_secs(90),
            root: None,
            worker: None,
            protocol: None,
        }
    }
}

impl Session {
    fn worker(&mut self) -> Result<&mut Worker, Fault> {
        if self.worker.is_none() {
            let guard = Attestation::capture()?;
            let worker = Worker::start_attested(self.timeout, &guard)?;
            self.worker = Some(Lease {
                guard,
                worker,
                used: false,
            });
        }
        let lease = self.worker.as_mut().unwrap();
        lease.used = true;
        lease.check()?;
        Ok(&mut lease.worker)
    }

    fn acquire(&self, call: &mut Call, p: &Params, file: Option<&Path>) -> Result<(), Fault> {
        if let Some(path) = file {
            (call.source, call.unit, call.receipt) =
                packages::input(path, self.root.as_deref(), p.budget)?;
        } else {
            let source = p
                .source
                .as_deref()
                .ok_or_else(|| Fault::params("Missing source"))?;
            let default = if p.lean == Some(true) || call.command == "import" {
                "Main.lean"
            } else {
                "Main.lath"
            };
            let unit = p.unit.as_deref().unwrap_or(default);
            if unit.is_empty()
                || unit.len() > 4096
                || unit.contains(['\\', ':'])
                || unit.split('/').any(|part| {
                    matches!(part, "" | "." | "..") || part.chars().any(char::is_control)
                })
            {
                return Err(Fault::params("Invalid source unit"));
            }
            if let Some(root) = &self.root {
                if call.version != 2 || p.unit.is_none() {
                    return Err(Fault::params("A project session requires a v2 source unit"));
                }
                let (captured, key, receipt) =
                    packages::input(&root.join(unit), Some(root), p.budget)?;
                if key != unit || captured != source {
                    return Err(Fault::new(
                        "edit.conflict",
                        "The project source has changed",
                    ));
                }
                call.receipt = receipt;
            } else {
                call.receipt = packages::memory(source, unit, p.budget)?;
            }
            call.source = source.to_owned();
            call.unit = unit.to_owned();
        }
        Self::preconditions(call, p)
    }

    fn preconditions(call: &Call, p: &Params) -> Result<(), Fault> {
        let revision = sha256(call.source.as_bytes());
        if call.receipt["revisions"][&call.unit] != revision
            || !call.receipt["snapshot"].is_string()
        {
            return Err(Fault::unavailable(
                "snapshot.incomplete",
                "Source identity is unavailable",
            ));
        }
        if p.revision.as_ref().is_some_and(|r| *r != revision)
            || p.snapshot
                .as_ref()
                .is_some_and(|s| call.receipt["snapshot"] != *s)
        {
            return Err(Fault::new(
                "edit.conflict",
                "The supplied revision or snapshot is stale",
            ));
        }
        Ok(())
    }

    fn process(
        &mut self,
        call: &mut Call,
        p: &Params,
        file: Option<&Path>,
    ) -> Result<Value, Fault> {
        call.ci_requested = call.command == "ci";
        if matches!(
            call.command.as_str(),
            "check" | "verify" | "audit" | "ci" | "doc" | "roundtrip"
        ) {
            if let Some(directory) = file.filter(|path| path.is_dir()) {
                if p.against.is_some() || p.expand.is_some() || p.search.is_some() {
                    return Err(Fault::params(
                        "Expected a single manuscript for a comparison or query",
                    ));
                }
                let (root, receipt) =
                    packages::project_input(directory, self.root.as_deref(), p.budget)?;
                if receipt["revisions"]
                    .as_object()
                    .is_none_or(|m| m.is_empty())
                {
                    return Err(Fault::new("package.empty", "Expected a manuscript"));
                }
                call.receipt = receipt;
                if p.snapshot
                    .as_ref()
                    .is_some_and(|s| call.receipt["snapshot"] != *s)
                {
                    return Err(Fault::new("edit.conflict", "The project snapshot is stale"));
                }
                let result = self.manuscript(call, p, Some(&root));
                let (next, receipt) =
                    packages::project_input(directory, self.root.as_deref(), p.budget)?;
                if next != root || receipt != call.receipt {
                    return Err(Fault::new(
                        "edit.conflict",
                        "The project changed during the request",
                    ));
                }
                return result;
            }
        }
        if call.command == "test" {
            if let Some(directory) = file.filter(|path| path.is_dir()) {
                return self.test_directory(call, p, directory);
            }
        }
        if call.command == "lint" {
            if let Some(directory) = file.filter(|path| path.is_dir()) {
                return self.lint_directory(call, p, directory);
            }
        }
        let response = self.execute(call, p, file);
        if !call.receipt.is_null() {
            let bound = self.root.as_ref().map(|root| root.join(&call.unit));
            if let Some(path) = file.or(bound.as_deref()) {
                let current = packages::input(path, self.root.as_deref(), p.budget)?;
                if current.0 != call.source || current.1 != call.unit || current.2 != call.receipt {
                    return Err(Fault::new(
                        "edit.conflict",
                        "The manuscript or project changed during the request",
                    ));
                }
            }
        }
        response
    }

    fn execute(
        &mut self,
        call: &mut Call,
        p: &Params,
        file: Option<&Path>,
    ) -> Result<Value, Fault> {
        let command = call.command.as_str();
        if command == "capabilities" {
            let lean = self.worker()?.capabilities()?;
            return Ok(json!({"methods":if call.version==1 {LEGACY}else{METHODS},"lean":lean}));
        }
        self.acquire(call, p, file)?;
        call.candidate_id.clone_from(&p.candidate_id);
        if call.command == "lint" {
            return self.lint_file(call, p, file);
        }
        if call.command == "test" {
            return self.test_file(call, p, file);
        }
        if call.command == "format" {
            return self.format_file(call, p, file);
        }
        let project = call.receipt["mode"] == "project";
        if matches!(
            call.command.as_str(),
            "check" | "audit" | "ci" | "doc" | "import" | "export" | "prove" | "simplify"
        ) || (project
            && call.version == 2
            && p.lean != Some(true)
            && matches!(call.command.as_str(), "verify" | "roundtrip")
            && p.against.is_none()
            && p.expand.is_none()
            && p.search.is_none())
        {
            let root = if project {
                Some(match file {
                    Some(path) => {
                        crate::settings::resolve(path, self.root.as_deref(), p.budget)?.root
                    }
                    None => self
                        .root
                        .clone()
                        .ok_or_else(|| Fault::params("Missing project root"))?,
                })
            } else {
                None
            };
            return self.manuscript(call, p, root.as_deref());
        }
        self.execute_input(call, p, None)
    }

    fn manuscript(&mut self, call: &Call, p: &Params, root: Option<&Path>) -> Result<Value, Fault> {
        if call.command == "ci" && !call.unit.is_empty() && !call.unit.ends_with(".lath") {
            return Err(Fault::params("Expected a .lath manuscript for CI"));
        }
        if call.unit.ends_with(".lean") && call.command != "import" {
            return Err(Fault::params("Expected a Lath manuscript"));
        }
        match call.command.as_str() {
            "ci" => self.ci(call, p, root),
            "doc" => self.article(call, root),
            "prove" | "simplify" | "import" | "export" | "roundtrip" => self.action(call, p, root),
            "check" | "audit" | "verify" => {
                let report = self.assessment(call, root)?;
                ci::evaluation(call, report)
            }
            _ => Err(Fault::params("Unsupported manuscript action")),
        }
    }

    fn execute_input(
        &mut self,
        call: &Call,
        p: &Params,
        cancelled: Option<&std::sync::atomic::AtomicBool>,
    ) -> Result<Value, Fault> {
        let command = call.command.as_str();
        let source = call.source.as_str();
        let unit = call.unit.as_str();
        let budget = call.receipt["settings"]["budget"]
            .as_u64()
            .and_then(|b| u16::try_from(b).ok())
            .filter(|n| *n <= 4096)
            .ok_or_else(|| {
                Fault::unavailable("snapshot.incomplete", "Missing effective search budget")
            })?;
        let lean = p.lean.unwrap_or(false);
        if !lean {
            let tree = parser::parse(source, "document").map_err(|e| {
                Fault::new("syntax.unsupported", e.message).at([e.offset, e.offset])
            })?;
            if !tree.complete {
                let span = tree.diagnostics.first().map_or([0, 0], |d| d.span);
                return Err(
                    Fault::new("syntax.unsupported", "Expected a complete Lath document").at(span),
                );
            }
        }
        let decl = p.declaration.as_deref().unwrap_or_default();
        let step = p.step.as_deref().unwrap_or_default();
        match command {
            "ir" if lean => {
                let declarations = lean_import::inspect(source).map_err(|e| {
                    Fault::new("syntax.unsupported", e.message).at([e.offset, e.offset])
                })?;
                Ok(
                    json!({"version":1,"verified":false,"declarations":declarations,
                    "revision":sha256(source.as_bytes()),"diagnostics":[]}),
                )
            }
            "ir" => {
                let mut report = mir::resolve(source, unit)?;
                report["revision"] = json!(sha256(source.as_bytes()));
                diagnostics::locate(&mut report, source);
                if call.version == 1 {
                    let local = completion::inspect(source, unit, budget);
                    report["requirements"] = report["obligations"].take();
                    report["obligations"] = json!(select::holes(&local));
                }
                Ok(report)
            }
            "inspect" | "search" | "explain" => {
                let mut report = completion::inspect(source, unit, budget);
                diagnostics::locate(&mut report, source);
                let mut view = select::select(
                    source,
                    unit,
                    &report,
                    decl,
                    step,
                    command == "search",
                    budget,
                )?;
                if call.version == 2 && command == "search" {
                    choices::attach(call, &report, &mut view)?;
                }
                if command == "explain" {
                    view["derivation"] = report;
                }
                Ok(view)
            }
            "try" | "apply" => {
                let replacement = p.replacement.as_deref().unwrap_or_default();
                // Reject an invalid splice before launching Lean. The local
                // view cannot authorize an edit. Recompute the selection on
                // the frozen baseline and again before issuing a permit.
                let local = completion::inspect(source, unit, budget);
                let selected = select::locate(source, &local, decl, step)?;
                trial::replace(source, &local, &selected, replacement)?;
                let run = |worker: &mut Worker| {
                    trial::run(
                        worker,
                        source,
                        unit,
                        decl,
                        step,
                        replacement,
                        budget,
                        p.draft.unwrap_or(false),
                    )
                };
                let worker = self.worker()?;
                let mut report = match cancelled {
                    Some(flag) => repair::interruptible(flag, worker, run)?,
                    None => run(worker)?,
                };
                diagnostics::locate(&mut report["before"], source);
                let changed = report["source"].take();
                if let Some(text) = changed.as_str() {
                    diagnostics::locate(&mut report["after"], text);
                    report["diagnostics"] = report["after"]["diagnostics"].clone();
                }
                report["source"] = changed;
                Ok(report)
            }
            "verify" | "compare" => {
                if lean && p.against.is_some() {
                    return Err(Fault::new(
                        "migration.comparison",
                        "Use the Lath candidate and a Lean baseline",
                    ));
                }
                let worker = self.worker()?;
                let mut report = if lean {
                    conversion_report(conversion::natural::from_lean(worker, source, unit, budget))?
                } else if let Some(against) = &p.against {
                    compare::against(
                        worker,
                        source,
                        unit,
                        against,
                        p.baseline_lean.unwrap_or(false),
                        budget,
                    )?
                } else {
                    completion::verify(worker, source, unit, budget)
                };
                if p.expand.is_some() || p.search.is_some() {
                    queries(worker, &mut report, p, budget)?;
                }
                if !lean {
                    diagnostics::verified_view(&mut report, source);
                }
                Ok(report)
            }
            "roundtrip" => conversion_report(if lean {
                conversion::natural::from_lean(self.worker()?, source, unit, budget)
            } else {
                conversion::natural::from_lath(self.worker()?, source, unit, budget)
            }),
            "to-lean" => {
                let mut report = completion::inspect(source, unit, budget);
                diagnostics::locate(&mut report, source);
                let text = report["emission"]["code"].take();
                Ok(
                    json!({"verified":false,"text":text,"revision":sha256(source.as_bytes()),
                    "state": if report["state"]=="unavailable" {"unavailable"} else if text.is_string() {"preview"}else{"incomplete"},
                    "diagnostics":report["diagnostics"]}),
                )
            }
            "from-lean" => {
                let mut report = conversion_report(if p.explicit {
                    conversion::natural::from_lean_explicit(self.worker()?, source, unit)
                } else {
                    conversion::natural::from_lean(self.worker()?, source, unit, budget)
                })?;
                // A retained reconstruction can still contain plausible
                // mathematical text. Never print it as a successful import.
                let text = if report["verified"] == true {
                    report["lath"].take()
                } else {
                    Value::Null
                };
                Ok(
                    json!({"verified":false,"text":text,"revision":sha256(source.as_bytes()),
                    "state": if report["status"]=="unavailable" {"unavailable"} else if text.is_string() {"preview"}else{"incomplete"},
                    "explicit":p.explicit,"status":report["status"],"class":report["class"],
                    "diagnostics":report["diagnostics"],"reading":report["reading"]}),
                )
            }
            _ => Err(Fault::new("method_not_found", "Unsupported Lath request")),
        }
    }

    fn reply(&mut self, call: &Call, response: Result<Value, Fault>) -> Value {
        // Revalidate after the manuscript and baseline have been reopened.
        // Preserve a transport fault such as a timeout, never its partial
        // evidence. Recovery is allowed only on a later request.
        let mut response = response;
        if let Some(lease) = &mut self.worker {
            if std::mem::take(&mut lease.used) {
                if let Err(fault) = lease.check() {
                    response = Err(match response {
                        Err(e) if e.exit == 3 => e,
                        Ok(report)
                            if report["state"] == "unavailable"
                                || report["status"] == "unavailable" =>
                        {
                            let cause = &report["diagnostics"][0];
                            match (cause["code"].as_str(), cause["message"].as_str()) {
                                (Some(code), Some(message)) => Fault::unavailable(code, message),
                                _ => fault,
                            }
                        }
                        _ => fault,
                    });
                }
            }
        }
        if call.ci_requested {
            response = Ok(match (ci::active(call), response) {
                (Err(fault), _) | (_, Err(fault)) => ci::failure(call, fault),
                (Ok(()), Ok(out)) => out,
            });
        }
        let mut out = diagnostics::envelope(call, response);
        if out["exitCode"] == 3 {
            self.worker.take();
        }
        if call.version == 1 {
            let mut legacy = json!({"version":1,"id":call.id});
            let field = if out["error"].is_null() {
                "result"
            } else {
                "error"
            };
            legacy[field] = out[field].take();
            legacy
        } else {
            out
        }
    }
}

fn conversion_report(report: Value) -> Result<Value, Fault> {
    let accepted = report["status"] == "converted";
    if report["verified"] != accepted
        || report["converted"] != accepted
        || (accepted
            && (!matches!(report["class"].as_str(), Some("natural" | "structured"))
                || report["replay"]["verified"] != true
                || report["replay"]["audit"]["audited"] != true
                || !report["reconstructed"].is_string()))
    {
        return Err(Fault::unavailable(
            "evidence.missing",
            "Incomplete conversion evidence",
        ));
    }
    Ok(report)
}

// Additional Meta queries only use the compiler's already checked program.
// They cannot establish verification, alter a proof or bypass a failed audit.
fn queries(worker: &mut Worker, report: &mut Value, p: &Params, budget: u16) -> Result<(), Fault> {
    if report["verified"] != true {
        return Ok(());
    }
    let endpoint = if p.lean == Some(true) {
        &report["replay"]
    } else {
        &*report
    };
    let mut request = endpoint["first"]["request"].clone();
    let expected = &endpoint["first"]["result"];
    if request["method"] != "verify"
        || !request["params"].is_object()
        || expected["status"] != "accepted"
    {
        return Err(Fault::unavailable(
            "evidence.missing",
            "Missing checked program",
        ));
    }
    let mut names = Vec::new();
    for name in p.search.iter().flatten() {
        if !names.contains(name) {
            names.push(name.clone());
        }
    }
    request["params"]["expand"] = json!(p.expand.iter().collect::<Vec<_>>());
    request["params"]["search"] = json!(names);
    request["params"]["budget"] = json!(budget);
    crate::evidence::validate_params(&request["params"]).map_err(Fault::params)?;
    let reply = worker.verify_generated(request, false)?;
    let actual = reply.result();
    for key in [
        "status",
        "declarations",
        "axioms",
        "unapproved",
        "auxiliaries",
        "auxiliaryEvidence",
        "closure",
    ] {
        if actual[key] != expected[key] {
            return Err(Fault::unavailable(
                "evidence.mismatch",
                "Additional query changed the checked evidence",
            ));
        }
    }
    report["leanQueries"] = json!({"search":actual["search"],"expansions":actual["expansions"]});
    Ok(())
}

#[cfg(all(test, feature = "qualification"))]
mod tests {
    use super::*;

    #[test]
    fn revoked_worker_discards_evidence_and_recovers() {
        const REQUEST: &[u8] = br#"{"version":2,"id":4,"method":"capabilities","params":{}}"#;
        let mut session = Session {
            timeout: Duration::from_micros(1),
            ..Session::default()
        };
        let failed = session.request(REQUEST);
        assert_eq!(failed["exitCode"], 3);
        assert_eq!(failed["error"]["code"], "timeout");
        assert!(failed["result"].is_null() && session.worker.is_none());

        session.timeout = Duration::from_secs(180);
        assert_eq!(session.request(REQUEST)["exitCode"], 0);
        let cancellation = session.worker.as_ref().unwrap().worker.cancellation();
        cancellation.cancel();
        let revoked = session.request(REQUEST);
        assert_eq!(revoked["exitCode"], 3);
        assert_eq!(revoked["error"]["code"], "evidence.revoked");
        assert!(revoked["result"].is_null() && session.worker.is_none());

        assert_eq!(session.request(REQUEST)["exitCode"], 0);
        // Exercise revocation after a successful response and before release.
        let worker = session.worker().unwrap();
        let handshake = worker.capabilities().unwrap();
        worker.cancellation().cancel();
        let call = Call {
            version: 2,
            command: "capabilities".into(),
            ..Call::default()
        };
        let response = session.reply(&call, Ok(json!({"lean":handshake,"methods":METHODS})));
        assert_eq!(response["exitCode"], 3);
        assert!(response["result"].is_null() && session.worker.is_none());
    }
}
