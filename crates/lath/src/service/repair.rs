//! A file repair can only consume the freshly checked result of the exact
//! author-selected trial. There is no entry point accepting saved evidence.
use super::{compare, select, trial, Call, Fault, Lease, Params, Session};
use crate::{
    closure, evidence, packages::repair::Capture, settings::sha256, worker::Worker, Error,
};
use serde_json::{json, Value};
use std::{
    path::Path,
    sync::atomic::{AtomicBool, Ordering},
    thread,
    time::Duration,
};

fn cancelled(flag: &AtomicBool) -> Result<(), Fault> {
    if flag.load(Ordering::Acquire) {
        Err(Fault::unavailable("edit.cancelled", "Repair cancelled"))
    } else {
        Ok(())
    }
}

// Notify the worker even when the request is blocked waiting for Lean.
pub(super) fn interruptible<T>(
    flag: &AtomicBool,
    worker: &mut Worker,
    operation: impl FnOnce(&mut Worker) -> Result<T, Fault>,
) -> Result<T, Fault> {
    monitor(flag, worker.cancellation(), || operation(worker))
}

pub(super) fn monitor<T>(
    flag: &AtomicBool,
    handle: crate::worker::Cancellation,
    operation: impl FnOnce() -> Result<T, Fault>,
) -> Result<T, Fault> {
    cancelled(flag)?;
    let stop = AtomicBool::new(false);
    struct Stop<'a>(&'a AtomicBool);
    impl Drop for Stop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }
    let result = thread::scope(|scope| {
        let listener = thread::Builder::new()
            .spawn_scoped(scope, || {
                while !stop.load(Ordering::Acquire) {
                    if flag.load(Ordering::Acquire) {
                        handle.cancel();
                        return;
                    }
                    thread::park_timeout(Duration::from_millis(10));
                }
            })
            .map_err(|e| Fault::unavailable("edit.cancelled", e.to_string()))?;
        let finish = Stop(&stop);
        let result = operation();
        drop(finish);
        listener.thread().unpark();
        result
    });
    cancelled(flag)?;
    result
}

// Only the one-shot Linux CLI installs these process-wide handlers. The
// handler performs one lock-free store. Filesystem work and cleanup stay
// on the calling thread, including during the publication window.
static INTERRUPTED: AtomicBool = AtomicBool::new(false);
static INSTALLED: AtomicBool = AtomicBool::new(false);

extern "C" fn interrupt(_: i32) {
    INTERRUPTED.store(true, Ordering::Release);
}

pub(super) struct Interrupts(Vec<(i32, usize)>);

// On Linux x86-64, sighandler_t is one word and SIG_ERR is (void *) -1.
// Use a raw word here because SIG_DFL and SIG_IGN are not function pointers.
unsafe extern "C" {
    fn signal(number: i32, handler: usize) -> usize;
}

impl Interrupts {
    pub(super) fn install() -> Result<Self, Fault> {
        let error =
            || Fault::unavailable("edit.cancelled", "Cannot install repair signal handlers");
        if INSTALLED.swap(true, Ordering::AcqRel) {
            return Err(error());
        }
        let mut guard = Self(Vec::with_capacity(2));
        INTERRUPTED.store(false, Ordering::Release);
        for number in [2, 15] {
            // SAFETY: SIGINT and SIGTERM accept the C handler above. Its
            // address remains live until and after restoration.
            let old = unsafe { signal(number, interrupt as *const () as usize) };
            if old == usize::MAX {
                return Err(error());
            }
            guard.0.push((number, old));
        }
        Ok(guard)
    }

    pub(super) fn flag(&self) -> &AtomicBool {
        &INTERRUPTED
    }
}

impl Drop for Interrupts {
    fn drop(&mut self) {
        for &(number, old) in self.0.iter().rev() {
            // SAFETY: restore exactly the disposition returned by signal.
            unsafe { signal(number, old) };
        }
        INSTALLED.store(false, Ordering::Release);
    }
}

fn missing() -> Fault {
    Fault::unavailable("edit.revoked", "Missing or mismatched repair evidence")
}

// The verifier has already checked the independent statement and performed
// the closure audit. Reconstruct the complete per-root inventories from both
// endpoints before any bytes can be published.
pub(super) fn audited(report: &Value, unit: &str, source: &str) -> Result<(), Fault> {
    let audit = &report["audit"];
    let revision = sha256(source.as_bytes());
    if report["verified"] != true
        || report["state"] != "verified"
        || report["unit"] != unit
        || report["revision"] != revision
        || report["completion"]["evidence"] != "checked"
        || report["resolution"]["complete"] != true
        || report["baseline"]["revision"] != revision
        || report["baseline"]["unit"] != unit
        || report["baseline"]["holes"] != json!([])
        || report["diagnostics"] != json!([])
        || audit["audited"] != true
        || audit["comparison"]["revision"] != revision
        || audit["comparison"]["unit"] != unit
        || audit["comparison"]["corresponds"] != true
        || audit["inventories"]["first"] != audit["inventories"]["second"]
        || report["first"]["result"]["declarations"] != report["second"]["result"]["declarations"]
    {
        return Err(missing());
    }
    for key in ["first", "second"] {
        let endpoint = &report[key];
        let params = &endpoint["request"]["params"];
        let result = &endpoint["result"];
        if endpoint["request"]["method"] != "verify"
            || endpoint["request"]["version"] != 2
            || params["closure"] != 1
            || params["code"] != report["emission"]["code"]
            || params["names"] != report["emission"]["names"]
            || result["status"] != "accepted"
            || evidence::validate_result(result, params).is_err()
            || closure::inventories(result).map_err(|_| missing())? != audit["inventories"][key]
        {
            return Err(missing());
        }
    }
    Ok(())
}

// Recreate exactly the same selected splice, including any required
// calculation header. A matching claim cannot authorize a different edit.
fn approved<'a>(call: &Call, p: &Params, trial: &'a Value) -> Result<&'a str, Fault> {
    let declaration = p.declaration.as_deref().ok_or_else(missing)?;
    let selector = p.step.as_deref().ok_or_else(missing)?;
    let replacement = p.replacement.as_deref().ok_or_else(missing)?;
    let before = &trial["before"];
    let after = &trial["after"];
    let proposed = trial["source"].as_str().ok_or_else(missing)?;
    let selected = select::locate(&call.source, before, declaration, selector)?;
    let (changed, diff) = trial::replace(&call.source, before, &selected, replacement)?;
    if proposed != changed
        || trial["diff"] != diff
        || trial["applied"] != false
        || trial["revision"] != sha256(call.source.as_bytes())
        || trial["revision"].as_str() != p.revision.as_deref()
        || trial["revision"] != before["revision"]
        || before["unit"] != call.unit
        || before["state"] == "unavailable"
        || after["unit"] != call.unit
        || after["revision"] != sha256(proposed.as_bytes())
        || trial["state"] != after["state"]
        || trial["verified"] != after["verified"]
        || after["baselineRevision"] != trial["revision"]
        || after["statementPreserved"] != true
        || after["definitionsPreserved"] != true
        || after["comparison"]["baselineRevision"] != trial["revision"]
        || after["comparison"]["revision"] != after["revision"]
        || trial["axiomDelta"] != after["axiomDelta"]
        || trial["dependencyDelta"] != after["dependencyDelta"]
        || !compare::consistent(before, after)
    {
        return Err(missing());
    }
    if proposed == call.source {
        return Err(Fault::new("edit.unchanged", "Replacement has no effect"));
    }
    if before["verified"] == true {
        audited(before, &call.unit, &call.source)?;
    }
    if trial["verified"] == true {
        audited(after, &call.unit, proposed)?;
    } else if p.draft == Some(true) {
        audited_draft(call, trial, proposed, &selected)?;
    } else {
        return Err(missing());
    }
    Ok(proposed)
}

// Validate a single isolated step without authorizing a write or giving
// verification credit to its incomplete document.
pub(super) fn audited_draft(
    call: &Call,
    trial: &Value,
    proposed: &str,
    selected: &select::Step<'_>,
) -> Result<(), Fault> {
    let step = &trial["stepAudit"];
    let after = &trial["after"];
    let (_, draft) =
        trial::draft_source(proposed, &trial["before"], after, selected).ok_or_else(missing)?;
    if trial["state"] != "incomplete"
        || trial["verified"] != false
        || step["step"] != format!("s{}", selected.ordinal)
        || step["declaration"] != selected.entry["declaration"]
        || step["revision"] != after["revision"]
        || step["statement"] != selected.entry["goal"]
        || step["verified"] != true
        || step["source"] != draft
    {
        return Err(missing());
    }
    audited(&step["report"], &call.unit, &draft)
}

/// Only this module can issue a permit, borrowing the frozen source and
/// authorized replacement for this synchronous publication.
pub(crate) struct RepairPermit<'a> {
    call: &'a Call,
    proposed: &'a str,
    snapshot: &'a str,
    lease: &'a Lease,
    cancelled: &'a AtomicBool,
}

impl RepairPermit<'_> {
    pub(crate) fn original(&self) -> &str {
        &self.call.source
    }

    pub(crate) fn proposed(&self) -> &str {
        self.proposed
    }

    pub(crate) fn snapshot(&self) -> &str {
        self.snapshot
    }

    pub(crate) fn unit(&self) -> &str {
        &self.call.unit
    }

    pub(crate) fn check(&mut self) -> Result<(), Error> {
        if self.cancelled.load(Ordering::Acquire) {
            return Err(Error::new(0, "edit.cancelled: repair cancelled"));
        }
        self.lease
            .check()
            .map_err(|e| Error::new(0, format!("edit.revoked: {}", e.message)))?;
        cancelled(self.cancelled).map_err(|_| Error::new(0, "edit.cancelled: repair cancelled"))
    }
}

// A successful project link cannot certify a cross-file proof. Relink
// the frozen project with only the proposed bytes substituted, and reject
// incoming as well as outgoing imports of the selected manuscript.
fn independent_unit(links: &Value, unit: &str, source: &str) -> Result<(), Fault> {
    let rows = links["modules"].as_array().ok_or_else(missing)?;
    let mut matches = rows.iter().filter(|m| m["path"] == unit);
    let selected = matches.next().ok_or_else(missing)?;
    let name = selected["name"].as_str().ok_or_else(missing)?;
    if links["complete"] != true
        || links["verified"] != false
        || matches.next().is_some()
        || selected["revision"] != sha256(source.as_bytes())
    {
        return Err(missing());
    }
    if selected["imports"] != json!([])
        || rows.iter().any(|r| {
            r["imports"]
                .as_array()
                .is_none_or(|imports| imports.iter().any(|i| i == name))
        })
    {
        return Err(Fault::new(
            "edit.unsupported",
            "Repair requires a self-contained manuscript without dependent imports",
        ));
    }
    Ok(())
}

impl Session {
    pub(super) fn apply_file(
        &mut self,
        call: &mut Call,
        p: &Params,
        file: &Path,
        flag: &AtomicBool,
    ) -> Result<Value, Fault> {
        cancelled(flag)?;
        let (capture, source, unit, receipt) = Capture::open(file, self.root.as_deref(), p.budget)?;
        (call.source, call.unit, call.receipt) = (source, unit, receipt);
        Self::preconditions(call, p)?;
        if p.revision.is_none() || (call.receipt["mode"] == "project" && p.snapshot.is_none()) {
            return Err(Fault::params(
                "Repair requires the revision and, in a project, the snapshot",
            ));
        }
        cancelled(flag)?;
        let mut report = self.execute_input(call, p, Some(flag))?;
        cancelled(flag)?;
        report["newRevision"] = Value::Null;
        report["newSnapshot"] = Value::Null;
        if report["state"] == "unavailable"
            || (report["verified"] != true && report["stepAudit"]["verified"] != true)
        {
            return Ok(report);
        }
        let proposed = approved(call, p, &report)?;
        if call.receipt["mode"] == "project" {
            let linked = capture.links(proposed)?.ok_or_else(missing)?;
            independent_unit(&linked, &call.unit, proposed)?;
        }
        let lease = self.worker.as_mut().ok_or_else(missing)?;
        let mut permit = RepairPermit {
            call,
            proposed,
            lease,
            snapshot: call.receipt["snapshot"].as_str().ok_or_else(missing)?,
            cancelled: flag,
        };
        permit.check()?;
        // Storage reopens the input and checks the permit while rollback is
        // still possible. Its final successful check commits the operation.
        let next = capture.publish(&mut permit)?;
        // A later cancellation cannot undo the already committed revision.
        lease.used = false;
        report["applied"] = json!(true);
        report["newRevision"] = next["revisions"][&call.unit].clone();
        report["newSnapshot"] = next["snapshot"].clone();
        Ok(report)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::service::apply;

    const ORIGINAL: &str =
        "theorem keep\nlet x : ℕ\nassume h : x = x\nshow x = x\nproof\nby h\nend\n";

    fn command() -> Vec<String> {
        [
            "apply",
            "Main.lath",
            "keep",
            "s1",
            "by reflexivity",
            "--revision",
            &sha256(ORIGINAL.as_bytes()),
        ]
        .into_iter()
        .map(String::from)
        .collect()
    }

    #[test]
    fn explicit_revision_and_read_only_streams() {
        let mut args = command();
        let active = AtomicBool::new(false);
        for invalid in [&args[..5], &args[..6]] {
            let reply = apply(invalid, &active);
            assert_eq!(reply["exitCode"], 2);
            assert_eq!(reply["error"]["code"], "invalid_params");
        }
        args[6] = "A".repeat(64);
        assert_eq!(apply(&args, &active)["error"]["code"], "invalid_params");
        args[0] = "try".into();
        assert_eq!(apply(&args, &active)["error"]["code"], "invalid_params");
        let mut session = Session::default();
        for version in [1, 2] {
            let request = json!({"version":version,"id":1,"method":"apply","params":{
                "source":ORIGINAL, "revision":sha256(ORIGINAL.as_bytes()),
                "declaration":"keep","step":"s1","replacement":"by reflexivity"
            }});
            let reply = session.request(request.to_string().as_bytes());
            assert_eq!(reply["error"]["code"], "method_not_found");
            assert!(reply.get("result").is_none_or(Value::is_null));
        }
    }

    #[test]
    fn cancellation_precedes_file_access() {
        let stopped = AtomicBool::new(true);
        let output = apply(&command(), &stopped);
        assert_eq!(output["exitCode"], 3);
        assert_eq!(output["error"]["code"], "edit.cancelled");
        assert!(output["result"].is_null() && output["snapshot"].is_null());
    }

    #[test]
    fn preserves_unrelated_bytes() {
        for end in ["\n", "\r\n"] {
            let source = ORIGINAL
                .replace("by h", "   by h   -- exact λ  ")
                .replace('\n', end);
            let before = crate::completion::inspect(&source, "Main.lath", 512);
            let selected = select::locate(&source, &before, "keep", "line:6").unwrap();
            for (candidate, shown) in [
                ("by reflexivity", "by reflexivity".to_owned()),
                ("x = x by h", format!("calculation{end}     x = x by h")),
            ] {
                let (changed, diff) =
                    trial::replace(&source, &before, &selected, candidate).unwrap();
                let [a, b] = select::span(&diff["span"]).unwrap();
                assert_eq!(&source[a..b], "by h");
                assert_eq!(diff["before"], "by h");
                assert_eq!(diff["after"], shown);
                assert_eq!(changed, source.replace("by h", &shown));
            }
            for bad in [
                "by h\nend",
                "by h -- other",
                "by h\rassume h",
                "proof",
                "show x = x",
                "theorem keep",
                "by h\u{2028}end",
                "by h\0",
                "assume extra : x = x",
            ] {
                assert!(
                    trial::replace(&source, &before, &selected, bad).is_err(),
                    "{bad}"
                );
            }
        }
    }

    #[cfg(feature = "qualification")]
    #[test]
    fn verified_trial_is_bound_to_its_evidence() {
        let mut worker = Worker::start(Duration::from_secs(120)).unwrap();
        let call = Call {
            source: ORIGINAL.to_owned(),
            unit: "Main.lath".into(),
            ..Call::default()
        };
        let mut p = Params {
            declaration: Some("keep".into()),
            step: Some("s1".into()),
            replacement: Some("by reflexivity".into()),
            revision: Some(sha256(ORIGINAL.as_bytes())),
            ..Params::default()
        };
        let mut checked = trial::run(
            &mut worker,
            ORIGINAL,
            &call.unit,
            "keep",
            "s1",
            "by reflexivity",
            512,
            false,
        )
        .unwrap();
        assert_eq!(checked["verified"], true, "{}", checked["diagnostics"]);
        assert_eq!(
            approved(&call, &p, &checked).unwrap(),
            ORIGINAL.replace("by h", "by reflexivity")
        );
        for field in [
            "/after/baselineRevision",
            "/after/statementPreserved",
            "/after/definitionsPreserved",
            "/after/comparison/expected",
            "/after/comparison/actual",
            "/after/audit/audited",
            "/before/first/result/closure",
            "/after/first/result/closure",
            "/after/second/result/declarations/0/bodyExpr",
            "/after/audit/inventories/second",
            "/axiomDelta",
            "/dependencyDelta",
            "/diff/span",
            "/source",
        ] {
            let old = checked.pointer_mut(field).unwrap().take();
            assert!(!old.is_null(), "{field}");
            assert!(approved(&call, &p, &checked).is_err(), "{field}");
            *checked.pointer_mut(field).unwrap() = old;
        }
        p.replacement = Some("by h".into());
        assert!(approved(&call, &p, &checked).is_err());
    }
}
