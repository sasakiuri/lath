//! Check the full dependency graph of every interpretation of a frozen unit.
//! Keep raw replies as evidence. Only a definition requires no proof replay.

use super::{invalid, validate, Frozen};
use crate::{
    closure,
    settings::sha256,
    worker::{Reply, Worker, WorkerError},
};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

/// Cannot be constructed by deserializing a report.
#[derive(Debug, Serialize)]
pub struct Checked {
    baseline: Frozen,
    first: Reply,
    second: Reply,
    report: Value,
}

impl Checked {
    pub fn report(&self) -> &Value {
        &self.report
    }
}

fn withheld(cause: Value) -> Value {
    let code = cause["code"].as_str().unwrap_or_default();
    let state = match code {
        "proof.hole" | "proof.incomplete_dependency" | "proof.search_incomplete" => "incomplete",
        "correspondence.source" => {
            if cause["diagnostics"].as_array().is_some_and(|items| {
                !items.is_empty()
                    && items.iter().all(|issue| {
                        matches!(
                            issue["code"].as_str(),
                            Some("proof.hole" | "proof.incomplete_dependency")
                        )
                    })
            }) {
                "incomplete"
            } else {
                "rejected"
            }
        }
        "rejected" | "audit_failed" | "correspondence.mismatch" => "rejected",
        _ => "unavailable",
    };
    json!({"state":state,"verified":false,"audited":false,"cause":cause})
}

fn exchange_error(stage: &str, error: WorkerError) -> Value {
    withheld(json!({"stage":stage,"code":error.code,"message":error.message}))
}

fn difference(left: &Value, right: &Value) -> Vec<String> {
    let names = |array: &Value| -> BTreeSet<String> {
        array
            .as_array()
            .unwrap()
            .iter()
            .map(|n| n.as_str().unwrap().to_owned())
            .collect()
    };
    names(left).difference(&names(right)).cloned().collect()
}

// Inventories are computed from validated roots. An added or removed
// auxiliary has an empty inventory on the side where it did not occur.
fn delta(first: &Value, second: &Value) -> Value {
    let keys = |v: &Value| {
        v.as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>()
    };
    let mut changes = json!({});
    let empty = json!([]);
    for name in keys(first).union(&keys(second)) {
        let mut row = json!({});
        for field in ["dependencies", "axioms"] {
            let left = first.get(name).map_or(&empty, |v| &v[field]);
            let right = second.get(name).map_or(&empty, |v| &v[field]);
            row[field] = json!({"added":difference(right,left),"removed":difference(left,right)});
        }
        changes[name] = row;
    }
    changes
}

impl Frozen {
    /// Require transitive evidence even for the independent baseline.
    /// This entry point uses the default foundation and no extra assumptions.
    pub fn capture_audited(worker: &mut Worker, source: &str, unit: &str) -> Result<Self, Value> {
        Self::capture_inner(worker, source, unit, true).map_err(withheld)
    }

    /// Compare fresh checked endpoints. A theorem still needs replay of the
    /// written proof steps by its compiler. Its audit alone has no such power.
    pub fn audit(
        &self,
        source: &str,
        unit: &str,
        first: &Reply,
        second: &Reply,
    ) -> Result<Value, Value> {
        self.check(source, unit, first, second).map_err(withheld)
    }

    fn check(
        &self,
        source: &str,
        unit: &str,
        first: &Reply,
        second: &Reply,
    ) -> Result<Value, Value> {
        if self.unit != unit || self.revision != sha256(source.as_bytes()) {
            return Err(invalid("source", "changed unit or source revision"));
        }
        if !self.holes.is_empty() {
            return Err(json!({"code":"proof.hole","stage":"source","diagnostics":self.holes}));
        }
        if !self.original.precedes(&self.resolved) {
            return Err(invalid("baseline", "stale or unrelated interpretations"));
        }
        let mut inventories = json!({});
        let mut imports = BTreeMap::new();
        for (stage, reply) in [
            ("baseline", &self.original),
            ("resolved", &self.resolved),
            ("first", first),
            ("second", second),
        ] {
            if reply.request()["params"]["closure"] != 1 {
                return Err(invalid(stage, "missing transitive audit request"));
            }
            validate(reply, &self.targets, stage)?;
            let result = reply.result();
            let roots = closure::inventories(result).map_err(|e| invalid(stage, &e))?;
            // All four exchanges must agree on every shared import. Local
            // proofs may differ and are accounted for in the endpoint delta.
            for node in result["closure"]
                .as_array()
                .ok_or_else(|| invalid(stage, "missing graph"))?
            {
                let name = node["name"]
                    .as_str()
                    .ok_or_else(|| invalid(stage, "invalid name"))?;
                if roots.get(name).is_none()
                    && imports.insert(name, node).is_some_and(|v| v != node)
                {
                    return Err(invalid(stage, "inconsistent imported declaration"));
                }
            }
            inventories[stage] = roots;
        }
        let matched = self.compare(first, second)?;
        let definitions = self.targets.iter().all(|t| t.kind == "def");
        let changes = delta(&inventories["first"], &inventories["second"]);
        let mut report = json!({
            "version":1, "audited":true, "verified":definitions,
            "state":if definitions {"verified"} else {"proof_replay_required"},
            "policy":{"foundation":["Classical.choice","Quot.sound","propext"],"additional":[]},
            "comparison":matched, "delta":changes,
        });
        report["inventories"] = inventories;
        if !self.resolved.precedes(first) || !first.precedes(second) {
            return Err(invalid("endpoints", "session ended during comparison"));
        }
        Ok(report)
    }
}

/// Check a standalone unit made exclusively of mathematical definitions.
/// Replay each independent rendering after freezing the original.
pub fn verify_definitions(worker: &mut Worker, source: &str, unit: &str) -> Result<Checked, Value> {
    let baseline = Frozen::capture_audited(worker, source, unit)?;
    if !baseline.targets.iter().all(|t| t.kind == "def") {
        return Err(withheld(
            json!({"stage":"source","code":"proof.replay_required"}),
        ));
    }
    let mut replay = |stage, reply: &Reply| {
        worker
            .verify_generated(reply.request().clone(), true)
            .map_err(|e| exchange_error(stage, e))
    };
    let first = replay("first", &baseline.original)?;
    let second = replay("second", &baseline.resolved)?;
    let report = baseline.audit(source, unit, &first, &second)?;
    Ok(Checked {
        baseline,
        first,
        second,
        report,
    })
}

#[cfg(all(test, feature = "qualification"))]
mod live {
    use super::*;
    use crate::correspondence::request;
    use std::time::Duration;

    const UNIT: &str = "Manuscript";
    const NAT: &str = "define shiftOnce(n : ℕ) : ℕ = n + 1\ndefine shiftTwice(n : ℕ) : ℕ = shiftOnce(shiftOnce(n))";
    const PROOF: &str = "theorem keepValue\nlet n ∈ ℕ\nshow n = n\nproof\nby reflexivity\nend";
    const GOOD: &str = "theorem keepValue (n : ℕ) : n = n := rfl";

    fn endpoint(worker: &mut Worker, frozen: &Frozen, code: &str) -> Reply {
        let mut req = request(&frozen.targets, code);
        req["params"]["closure"] = json!(1);
        worker.verify_generated(req, false).unwrap()
    }

    fn refuse(name: &str, failure: Value, state: &str, code: &str) {
        assert_eq!(failure["state"], state, "{failure}");
        assert_eq!(failure["verified"], false);
        assert_eq!(failure["audited"], false);
        assert_eq!(failure["cause"]["code"], code, "{failure}");
        println!("K03 {name} {state}");
    }

    #[test]
    fn definitions_and_hidden_proofs() {
        let mut worker = Worker::start(Duration::from_secs(180)).unwrap();
        let source =
            "define twiceReal(x : ℝ) = 2 * x\ndefine fourTimes(x : ℝ) = twiceReal(twiceReal(x))";
        let checked = verify_definitions(&mut worker, source, UNIT).unwrap();
        let report = checked.report();
        assert_eq!(report["verified"], true);
        assert_eq!(report["audited"], true);
        for stage in ["baseline", "resolved", "first", "second"] {
            let roots = &report["inventories"][stage];
            let aux = "twiceReal._proof_1";
            assert!(roots[aux]["dependencies"].is_array(), "{stage}");
            for name in ["fourTimes", "twiceReal"] {
                let record = &roots[name];
                assert_eq!(
                    record["axioms"],
                    json!(["Classical.choice", "Quot.sound", "propext"])
                );
                let deps = record["dependencies"].as_array().unwrap();
                for required in [aux, "Classical.choice", "Quot.sound", "propext"] {
                    assert!(deps.contains(&json!(required)), "{stage} {name} {required}");
                }
                assert_eq!(deps.contains(&json!("twiceReal")), name == "fourTimes");
            }
        }
        println!("K03 hidden_dependencies verified");
    }

    #[test]
    fn source_and_proof_faults() {
        let mut worker = Worker::start(Duration::from_secs(180)).unwrap();
        let proof = Frozen::capture_audited(&mut worker, PROOF, UNIT).unwrap();
        let first = endpoint(&mut worker, &proof, GOOD);
        let alternate = endpoint(&mut worker,&proof,
            "theorem keepValue (n : ℕ) : n = n := Eq.mp (propext (Iff.rfl : (n = n) ↔ (n = n))) rfl");
        let report = proof.audit(PROOF, UNIT, &first, &alternate).unwrap();
        assert_eq!(report["verified"], false);
        assert_eq!(report["audited"], true);
        assert_eq!(
            report["delta"]["keepValue"]["axioms"]["added"],
            json!(["propext"])
        );
        assert_eq!(report["delta"]["keepValue"]["axioms"]["removed"], json!([]));
        println!("K03 theorem_delta audited");
        for (name, reason) in [("hole", "?gap"), ("sorry", "sorry"), ("admit", "admit")] {
            let source = PROOF.replace("reflexivity", reason);
            let incomplete = Frozen::capture_audited(&mut worker, &source, UNIT).unwrap();
            let a = endpoint(&mut worker, &incomplete, GOOD);
            let b = endpoint(&mut worker, &incomplete, GOOD);
            assert!(incomplete.compare(&a, &b).is_ok());
            refuse(
                name,
                incomplete.audit(&source, UNIT, &a, &b).unwrap_err(),
                "incomplete",
                "proof.hole",
            );
        }
        let unfinished = "lemma original\nshow ∀ x : ℕ, x = x\nproof\ntake x\nby ?gap\nend\nlemma downstream\nshow ∀ x : ℕ, x = x\nproof\nby original\nend";
        let error = Frozen::capture_audited(&mut worker, unfinished, UNIT).unwrap_err();
        assert!(error["cause"]["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "proof.incomplete_dependency"));
        refuse(
            "unfinished_dependency",
            error,
            "incomplete",
            "correspondence.source",
        );
        let axiom = "axiom uncheckedAssumption\nshow ∀ x : ℕ, x = x\nend";
        let error = Frozen::capture_audited(&mut worker, axiom, UNIT).unwrap_err();
        assert_eq!(error["cause"]["diagnostics"][0]["code"], "axiom.unapproved");
        refuse(
            "unauthorized_axiom",
            error,
            "rejected",
            "correspondence.source",
        );
        let bad = endpoint(
            &mut worker,
            &proof,
            "theorem keepValue (n : ℕ) : n = n := False",
        );
        refuse(
            "proof_rejection",
            proof.audit(PROOF, UNIT, &first, &bad).unwrap_err(),
            "rejected",
            "rejected",
        );
        let changed = endpoint(
            &mut worker,
            &proof,
            "theorem keepValue (n : ℕ) : n + 1 = n + 1 := rfl",
        );
        assert_eq!(changed.result()["status"], "accepted");
        let other = endpoint(&mut worker, &proof, GOOD);
        for (name, a, b, stage) in [
            ("forward_conversion", &changed, &other, "first"),
            ("reverse_conversion", &first, &changed, "second"),
        ] {
            let error = proof.audit(PROOF, UNIT, a, b).unwrap_err();
            assert_eq!(error["cause"]["stage"], stage);
            refuse(name, error, "rejected", "correspondence.mismatch");
        }
    }

    #[test]
    fn damaged_or_stale_audits() {
        let mut worker = Worker::start(Duration::from_secs(180)).unwrap();
        let mut checked = verify_definitions(&mut worker, NAT, UNIT).unwrap();
        assert_eq!(checked.report()["verified"], true);
        assert_eq!(
            checked.report()["inventories"]["first"]["shiftTwice"]["axioms"],
            json!([])
        );
        println!("K03 natural_control verified");
        let saved = checked.baseline.resolved.result["closure"].take();
        refuse(
            "missing_interpretation",
            checked
                .baseline
                .audit(NAT, UNIT, &checked.first, &checked.second)
                .unwrap_err(),
            "unavailable",
            "correspondence.incomplete",
        );
        checked.baseline.resolved.result["closure"] = saved;
        let gate = &checked.baseline;
        let a = &checked.first;
        let b = &mut checked.second;
        for (name, path, value) in [
            ("unknown_state", "/status", json!("unknown")),
            ("missing_graph", "/closure", json!(null)),
            ("missing_root", "/closure", json!([])),
            ("missing_proof", "/declarations/0/bodyExpr", json!(null)),
            ("missing_axioms", "/axioms/shiftTwice", json!(null)),
            (
                "unknown_axiom",
                "/declarations/0/axioms",
                json!(["injected"]),
            ),
            (
                "extra_dependency",
                "/declarations/1/dependencies",
                json!(["sorryAx"]),
            ),
        ] {
            let old = std::mem::replace(b.result.pointer_mut(path).unwrap(), value);
            let failure = gate.audit(NAT, UNIT, a, b).unwrap_err();
            refuse(name, failure, "unavailable", "correspondence.incomplete");
            *b.result.pointer_mut(path).unwrap() = old;
        }
        // Lean accepts the declarations. An unapproved foundation extension
        // in the first definition must remain visible in its caller.
        let hidden = endpoint(&mut worker,gate,
            "noncomputable def shiftOnce (n : ℕ) : ℕ := (fun _ : True => n + 1) Lean.trustCompiler\nnoncomputable def shiftTwice (n : ℕ) : ℕ := shiftOnce (shiftOnce n)");
        assert_eq!(
            hidden.result()["status"],
            "audit_failed",
            "{:?}",
            hidden.result()["diagnostics"]
        );
        for name in ["shiftOnce", "shiftTwice"] {
            assert_eq!(
                hidden.result()["unapproved"][name],
                json!(["Lean.trustCompiler"])
            );
        }
        refuse(
            "hidden_axiom",
            gate.audit(NAT, UNIT, a, &hidden).unwrap_err(),
            "rejected",
            "audit_failed",
        );
        let stale = |name, s: &str, u: &str, x: &Reply, y: &Reply| {
            refuse(
                name,
                gate.audit(s, u, x, y).unwrap_err(),
                "unavailable",
                "correspondence.incomplete",
            );
        };
        stale("stale_revision", &format!("{NAT}\n"), UNIT, a, b);
        stale("stale_unit", NAT, "Other", a, b);
        stale("replayed_request", NAT, UNIT, a, a);
        let no_audit = super::super::submit(&mut worker, &gate.targets, "second", false).unwrap();
        stale("ordinary_reply", NAT, UNIT, a, &no_audit);
        worker.cancellation().cancel();
        stale("cancelled", NAT, UNIT, a, b);
        let mut expired = Worker::start(Duration::from_nanos(1)).unwrap();
        refuse(
            "deadline",
            verify_definitions(&mut expired, NAT, UNIT).unwrap_err(),
            "unavailable",
            "timeout",
        );
        refuse(
            "closed_session",
            verify_definitions(&mut expired, NAT, UNIT).unwrap_err(),
            "unavailable",
            "closed",
        );
    }
}
