//! Compare the task fixed by the author with the resolved source and two
//! kernel-checked endpoints. A structural match never certifies a proof.

use crate::{
    baseline, core_compare, evidence, mir,
    settings::sha256,
    target_mir,
    worker::{Reply, Worker},
    Error,
};
use serde::Serialize;
use serde_json::{json, Value};

pub mod audit;

#[derive(Debug, Clone, Serialize)]
pub(crate) struct Target {
    pub(crate) name: String,
    pub(crate) kind: String,
    pub(crate) visibility: String,
    pub(crate) span: [usize; 2],
    pub(crate) code: String,
}

/// The baseline cannot be constructed from a candidate reply or a saved report.
#[derive(Debug, Serialize)]
pub struct Frozen {
    version: u8,
    unit: String,
    revision: String,
    environment: Value,
    targets: Vec<Target>,
    original: Reply,
    resolved: Reply,
    holes: Vec<Value>,
    verified: bool,
}

fn invalid(stage: &str, message: &str) -> Value {
    json!({"code":"correspondence.incomplete","stage":stage,"message":message})
}

fn local(stage: &str, error: Error) -> Value {
    json!({"code":"correspondence.source","stage":stage,"offset":error.offset,"message":error.message})
}

fn request(targets: &[Target], declarations: &str) -> Value {
    let names: Vec<_> = targets.iter().map(|t| t.name.as_str()).collect();
    json!({"version":2,"method":"verify",
           "params":{"code":format!("import Mathlib.Data.Real.Basic\n\n{declarations}\n"),"names":names}})
}

fn submit(
    worker: &mut Worker,
    targets: &[Target],
    stage: &str,
    closure: bool,
) -> Result<Reply, Value> {
    let lines: Vec<_> = targets.iter().map(|t| t.code.as_str()).collect();
    let mut req = request(targets, &lines.join("\n"));
    if closure {
        req["params"]["closure"] = json!(1);
    }
    let reply = worker
        .verify_generated(req, targets.first().is_some_and(|t| t.kind == "def"))
        .map_err(|e| json!({"stage":stage,"code":e.code,"message":e.message}))?;
    validate(&reply, targets, stage)?;
    for (i, target) in targets.iter().enumerate() {
        if reply.result["declarations"][i]["kind"] != target.kind {
            return Err(located(invalid(stage, "wrong target kind"), target, stage));
        }
    }
    Ok(reply)
}

// Freeze the authored task even if a proof in the draft cannot be replayed.
// This produces only identity propositions and definition bodies. It never
// creates an assumption out of a missing proof or accepts caller-supplied code.
pub(crate) fn claims(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    resolved: bool,
) -> Result<(Vec<Target>, Reply), Value> {
    let stage = if resolved { "resolved" } else { "baseline" };
    let targets = if resolved {
        let resolution = mir::resolve(source, unit).map_err(|e| local(stage, e))?;
        target_mir::render(&resolution)
    } else {
        baseline::interpret(source)
    }
    .map_err(|e| local(stage, e))?;
    let checked = submit(worker, &targets, stage, true)?;
    Ok((targets, checked))
}

fn validate(reply: &Reply, targets: &[Target], stage: &str) -> Result<(), Value> {
    let params = &reply.request["params"];
    evidence::validate_result(&reply.result, params).map_err(|e| invalid(stage, &e))?;
    if reply.result["status"] != "accepted" {
        return Err(json!({"stage":stage,"code":reply.result["status"],
                          "diagnostics":reply.result["diagnostics"]}));
    }
    let names: Vec<_> = targets.iter().map(|t| t.name.as_str()).collect();
    if targets.is_empty() || params["names"] != json!(names) {
        return Err(invalid(stage, "changed declaration inventory"));
    }
    Ok(())
}

fn located(mut difference: Value, target: &Target, stage: &str) -> Value {
    difference["declaration"] = json!(target.name);
    difference["span"] = json!(target.span);
    difference["stage"] = json!(stage);
    difference
}

fn compare_targets(
    targets: &[Target],
    expected: &Reply,
    actual: &Reply,
    stage: &str,
    endpoint: bool,
) -> Result<(), Value> {
    validate(actual, targets, stage)?;
    for (i, target) in targets.iter().enumerate() {
        core_compare::compare(
            &expected.result["declarations"][i],
            &actual.result["declarations"][i],
            &target.kind,
            endpoint,
        )
        .map_err(|d| located(d, target, stage))?;
    }
    // Auxiliary proofs can occur in the terms of a mathematical definition.
    // Compare their types too. A theorem proof may use further checked helpers.
    let auxiliary = actual.result["auxiliaryEvidence"]
        .as_array()
        .ok_or_else(|| invalid(stage, "missing auxiliary inventory"))?;
    for row in expected.result["auxiliaryEvidence"]
        .as_array()
        .ok_or_else(|| invalid("baseline", "missing auxiliary inventory"))?
    {
        let target = targets
            .iter()
            .find(|t| row["owner"] == t.name)
            .ok_or_else(|| invalid("baseline", "missing auxiliary owner"))?;
        let other = auxiliary
            .iter()
            .find(|a| a["name"] == row["name"])
            .ok_or_else(|| located(invalid(stage, "missing lifted proof"), target, stage))?;
        core_compare::compare_auxiliary(row, other).map_err(|d| located(d, target, stage))?;
    }
    Ok(())
}

fn matching_inventory(targets: &[Target], rendered: &[Target]) -> Result<(), Value> {
    if targets.is_empty() || targets.len() != rendered.len() {
        return Err(invalid("resolved", "missing or extra declarations"));
    }
    for (a, b) in targets.iter().zip(rendered) {
        if a.name != b.name || a.kind != b.kind || a.visibility != b.visibility || a.span != b.span
        {
            return Err(located(
                json!({"code":"correspondence.mismatch","path":"identity",
                                      "expected":a, "actual":b}),
                a,
                "resolved",
            ));
        }
    }
    Ok(())
}

impl Frozen {
    /// Derive both interpretations from the exact same bytes. The first
    /// interpreter receives neither the resolved graph nor emitted Lean.
    pub fn capture(worker: &mut Worker, source: &str, unit: &str) -> Result<Self, Value> {
        Self::capture_inner(worker, source, unit, false)
    }

    fn capture_inner(
        worker: &mut Worker,
        source: &str,
        unit: &str,
        closure: bool,
    ) -> Result<Self, Value> {
        let resolution = mir::resolve(source, unit).map_err(|e| local("resolved", e))?;
        let diagnostics = resolution["diagnostics"]
            .as_array()
            .ok_or_else(|| invalid("resolved", "missing diagnostics"))?;
        if diagnostics.iter().any(|d| d["code"] != "proof.hole") {
            return Err(json!({"code":"correspondence.source","stage":"resolved",
                              "diagnostics":diagnostics}));
        }
        let targets = baseline::interpret(source).map_err(|e| local("baseline", e))?;
        let rendered = target_mir::render(&resolution).map_err(|e| local("resolved", e))?;
        matching_inventory(&targets, &rendered)?;
        let original = submit(worker, &targets, "baseline", closure)?;
        let resolved = submit(worker, &rendered, "resolved", closure)?;
        compare_targets(&targets, &original, &resolved, "resolved", false)?;
        Ok(Self {
            version: 2,
            unit: unit.to_owned(),
            revision: sha256(source.as_bytes()),
            environment: json!({
                "protocol":2, "lean":include_str!("../../../lean-toolchain").trim(),
                "manifest":sha256(include_bytes!("../../../lake-manifest.json")),
                "adapter":sha256(include_bytes!("../../../backends/lean/Main.lean")),
                "search":sha256(include_bytes!("../../../backends/lean/Search.lean"))
            }),
            targets,
            original,
            resolved,
            holes: diagnostics.clone(),
            verified: false,
        })
    }

    /// Compare two later checks from the same pinned worker. Keep all four
    /// raw records for an audit. Proof structure and transitive dependencies
    /// are separate decisions even when both endpoints preserve the claim.
    pub fn compare(&self, first: &Reply, second: &Reply) -> Result<Value, Value> {
        if !self.resolved.precedes(first) || !first.precedes(second) {
            return Err(invalid(
                "endpoints",
                "stale, repeated or unrelated worker request",
            ));
        }
        compare_targets(&self.targets, &self.original, first, "first", true)?;
        compare_targets(&self.targets, &self.original, second, "second", true)?;
        Ok(
            json!({"version":self.version, "unit":self.unit, "revision":self.revision,
                  "environment":self.environment, "verified":false, "corresponds":true,
                  "openHoles":self.holes,
                  "first":sha256(first.request["params"]["code"].as_str().unwrap().as_bytes()),
                  "second":sha256(second.request["params"]["code"].as_str().unwrap().as_bytes())}),
        )
    }
}

#[cfg(all(test, feature = "qualification"))]
#[path = "../examples/correspondence/fixtures.rs"]
mod fixtures;

#[cfg(all(test, feature = "qualification"))]
mod live {
    use super::*;
    use std::time::Duration;

    #[test]
    fn source_and_session_controls() {
        let mut worker = Worker::start(Duration::from_secs(90)).unwrap();
        let source = "define advance(n : ℕ) : ℕ = n + 1";
        let good = Frozen::capture(&mut worker, source, "Controls").unwrap();
        let changed = mir::resolve("define advance(n : ℕ) : ℕ = n + 2", "Controls").unwrap();
        let rendered = target_mir::render(&changed).unwrap();
        matching_inventory(&good.targets, &rendered).unwrap();
        let other = submit(&mut worker, &rendered, "resolved", false).unwrap();
        let delta =
            compare_targets(&good.targets, &good.original, &other, "resolved", false).unwrap_err();
        assert_eq!(delta["code"], "correspondence.mismatch");
        assert_eq!(delta["stage"], "resolved");
        assert_eq!(delta["declaration"], "advance");
        assert!(delta["path"].as_str().unwrap().starts_with("bodyExpr"));
        let mut different = rendered.clone();
        different[0].visibility = "private".into();
        assert!(matching_inventory(&good.targets, &different).is_err());
        assert!(matching_inventory(&good.targets, &[]).is_err());

        let first = submit(&mut worker, &good.targets, "first", false).unwrap();
        let mut second = submit(&mut worker, &good.targets, "second", false).unwrap();
        assert!(good.compare(&first, &second).is_ok());
        for (a, b) in [
            (&first, &first),
            (&second, &first),
            (&good.resolved, &second),
        ] {
            assert_eq!(
                good.compare(a, b).unwrap_err()["code"],
                "correspondence.incomplete"
            );
        }
        let rechecked = Frozen::capture(&mut worker, source, "Controls").unwrap();
        assert!(rechecked.compare(&first, &second).is_err());
        for field in [
            "declarations",
            "auxiliaryEvidence",
            "axioms",
            "unapproved",
            "timingsNs",
        ] {
            let value = second
                .result
                .as_object_mut()
                .unwrap()
                .remove(field)
                .unwrap();
            assert!(good.compare(&first, &second).is_err(), "{field}");
            second.result[field] = value;
        }
        let bad = worker
            .verify_generated(
                request(
                    &good.targets,
                    "noncomputable def advance (n : ℕ) : ℕ := False",
                ),
                false,
            )
            .unwrap();
        assert_eq!(bad.result["status"], "rejected");
        assert!(good.compare(&first, &bad).is_err());
        worker.cancellation().cancel();
        assert!(good.compare(&first, &second).is_err());
        println!("K02 source_and_session_controls rejected");
    }

    #[test]
    fn checked_endpoints() {
        let mut worker = Worker::start(Duration::from_secs(90)).unwrap();
        let mut failures = Vec::new();
        for case in fixtures::cases() {
            let outcome = (|| -> Result<Value, Value> {
                let baseline = Frozen::capture(&mut worker, case.source, "Controls")?;
                assert_eq!(baseline.revision, sha256(case.source.as_bytes()));
                assert!(baseline.holes.is_empty() && !baseline.verified);
                let mut check = |code: &str| {
                    let reply = worker
                        .verify_generated(request(&baseline.targets, code), false)
                        .unwrap();
                    validate(&reply, &baseline.targets, "control")?;
                    Ok::<_, Value>(reply)
                };
                let first = check(case.first)?;
                let second = check(case.second)?;
                let verdict = baseline.compare(&first, &second);
                if case.accepted {
                    let report = verdict?;
                    assert_eq!(report["corresponds"], true);
                    assert_eq!(report["verified"], false);
                    Ok(json!("matched"))
                } else {
                    let Err(diff) = verdict else {
                        return Err(json!("accepted a changed claim"));
                    };
                    if diff["code"] != "correspondence.mismatch"
                        || !matches!(diff["stage"].as_str(), Some("first" | "second"))
                        || diff["path"].as_str().is_none_or(str::is_empty)
                        || diff["expected"] == diff["actual"]
                        || !diff["span"].is_array()
                    {
                        return Err(diff);
                    }
                    if case.id == "real_doubling_changed" {
                        assert_eq!(diff["stage"], "second");
                        assert_eq!(diff["declaration"], "realDoubling");
                        assert!(diff["path"].as_str().unwrap().starts_with("typeExpr.body."));
                    }
                    Ok(json!("mismatch"))
                }
            })();
            match outcome {
                Ok(result) => println!("K02 {} {}", case.id, result.as_str().unwrap()),
                Err(reason) => failures.push((case.id, reason)),
            }
        }
        assert!(failures.is_empty(), "{failures:?}");
    }
}
