//! Compare authored manuscripts in one pinned session. Expectations are inert
//! observations. Only the shared checker and independent frozen claims can
//! establish a result, including the validity of a meaning-changing mutant.

use super::super::{compare, repair::audited, Fault};
use super::controls::diagnostic_inventory;
use crate::{completion, worker::Worker};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

const UNIT: &str = "Case.lath";

fn invalid() -> Fault {
    Fault::new("test.invalid", "Expected complete, typed comparison inputs")
}

fn decode<T: DeserializeOwned + Serialize>(case: &Value) -> Result<T, Fault> {
    let value: T = serde_json::from_value(case.clone()).map_err(|_| invalid())?;
    // Serde also accepts positional representations of structs. Case records
    // require named fields at every level, including each delta and span.
    if !case.is_object() || serde_json::to_value(&value).map_err(|_| invalid())? != *case {
        return Err(invalid());
    }
    Ok(value)
}

fn manuscript(source: &str) -> bool {
    !source.trim().is_empty() && source.len() <= 4 * 1024 * 1024
}

fn names(list: &[String]) -> bool {
    list.iter().all(|s| !s.trim().is_empty()) && list.windows(2).all(|w| w[0] < w[1])
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Inventory {
    axioms: Vec<String>,
    dependencies: Vec<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Delta {
    added: Vec<String>,
    removed: Vec<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Expected {
    before: BTreeMap<String, Inventory>,
    after: BTreeMap<String, Inventory>,
    axiom_delta: BTreeMap<String, Delta>,
    dependency_delta: BTreeMap<String, Delta>,
}

impl Expected {
    fn valid(&self) -> bool {
        [&self.before, &self.after].into_iter().all(|entries| {
            !entries.is_empty()
                && entries.iter().all(|(key, entry)| {
                    !key.trim().is_empty() && names(&entry.axioms) && names(&entry.dependencies)
                })
        }) && [&self.axiom_delta, &self.dependency_delta]
            .into_iter()
            .all(|entries| {
                !entries.is_empty()
                    && entries.iter().all(|(key, delta)| {
                        !key.trim().is_empty() && names(&delta.added) && names(&delta.removed)
                    })
            })
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct DependencyCase {
    original: String,
    candidate: String,
    expected: Expected,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Change {
    declaration: String,
    code: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Mutation {
    source: String,
    differences: Vec<Change>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SemanticCase {
    original: String,
    candidate: String,
    mutations: Vec<Mutation>,
}

impl SemanticCase {
    fn valid(&self) -> bool {
        let mut seen = BTreeSet::new();
        manuscript(&self.original)
            && manuscript(&self.candidate)
            && !self.mutations.is_empty()
            && self.mutations.iter().all(|m| {
                manuscript(&m.source)
                    && seen.insert(m.source.as_str())
                    && !m.differences.is_empty()
                    && m.differences.iter().all(|d| {
                        !d.declaration.trim().is_empty()
                            && matches!(d.code.as_str(), "claim.changed" | "definition.changed")
                    })
            })
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Diagnostic {
    code: String,
    span: [usize; 2],
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Failure {
    state: String,
    diagnostics: Vec<Diagnostic>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct RegressionCase {
    failure: String,
    corrected: String,
    expected: Failure,
}

impl RegressionCase {
    fn valid(&self) -> bool {
        manuscript(&self.failure)
            && manuscript(&self.corrected)
            && matches!(self.expected.state.as_str(), "incomplete" | "rejected")
            && !self.expected.diagnostics.is_empty()
            && self.expected.diagnostics.iter().all(|d| {
                !d.code.trim().is_empty() && self.failure.get(d.span[0]..d.span[1]).is_some()
            })
    }
}

fn result(
    expected: Value,
    observed: Value,
    evidence: Value,
    valid: bool,
    unavailable: bool,
) -> Value {
    let mut out = json!({"passed":!unavailable && valid && expected == observed,"diagnostics":[]});
    out["expected"] = expected;
    out["observed"] = observed;
    out["evidence"] = evidence;
    if unavailable {
        out["unavailable"] = json!(true);
    }
    out
}

struct Check {
    report: Value,
    audited: bool,
    unavailable: bool,
}

impl Check {
    fn new(mut report: Value, source: &str) -> Self {
        let audited = audited(&report, UNIT, source).is_ok();
        let unavailable =
            report["state"] == "unavailable" || (report["verified"] == true && !audited);
        report["source"] = json!(source);
        Self {
            report,
            audited,
            unavailable,
        }
    }

    // The comparison deliberately retracts verification on a changed claim.
    // Preserve the standalone outcome first so a spelling or typing failure
    // cannot count as detection of an otherwise valid mathematical mutation.
    fn compare(worker: &mut Worker, frozen: compare::Original, source: &str, budget: u16) -> Self {
        let mut check = Self::new(completion::verify(worker, source, UNIT, budget), source);
        let report = &mut check.report;
        report["independent"] = json!({"state":report["state"],"verified":report["verified"],
            "audited":check.audited,"diagnostics":report["diagnostics"]});
        compare::apply(worker, report, source, UNIT, frozen);
        check.unavailable |= report["state"] == "unavailable";
        check
    }

    fn preserved(&self, before: &Check) -> bool {
        self.audited
            && self.report["verified"] == true
            && self.report["statementPreserved"] == true
            && self.report["definitionsPreserved"] == true
            && compare::consistent(&before.report, &self.report)
    }
}

fn freeze(worker: &mut Worker, source: &str, budget: u16) -> (compare::Original, Check) {
    let (claims, report) = compare::freeze(worker, source, UNIT, budget);
    (claims, Check::new(report, source))
}

pub(super) fn axiom_dependency(
    worker: &mut Worker,
    case: &Value,
    budget: u16,
) -> Result<Value, Fault> {
    let c: DependencyCase = decode(case)?;
    if !manuscript(&c.original) || !manuscript(&c.candidate) || !c.expected.valid() {
        return Err(invalid());
    }
    let (original, before) = freeze(worker, &c.original, budget);
    let after = Check::compare(worker, original, &c.candidate, budget);
    let valid = before.audited && after.preserved(&before);
    // Full maps include locally lifted proofs. Never default a missing list
    // or an unavailable comparison to an empty set.
    let observed = json!({"before":before.report["audit"]["inventories"]["first"],
        "after":after.report["audit"]["inventories"]["first"],
        "axiomDelta":after.report["axiomDelta"],
        "dependencyDelta":after.report["dependencyDelta"]});
    let mut evidence = json!({});
    evidence["original"] = before.report;
    evidence["candidate"] = after.report;
    Ok(result(
        json!(c.expected),
        observed,
        evidence,
        valid,
        before.unavailable || after.unavailable,
    ))
}

fn differences(report: &Value) -> Option<Vec<Value>> {
    let comparison = &report["comparison"];
    let differences = comparison["differences"].as_array()?;
    if comparison["corresponds"] != false
        || report["statementPreserved"] != false
        || report["verified"] != false
        || report["state"] != "rejected"
        || differences.is_empty()
        || report["diagnostics"] != comparison["differences"]
    {
        return None;
    }
    differences
        .iter()
        .map(|d| {
            let detail = &d["detail"];
            let code = d["code"].as_str()?;
            if !matches!(code, "claim.changed" | "definition.changed")
                || detail["code"] != "correspondence.mismatch"
                || detail["path"].as_str()?.is_empty()
                || detail.get("expected")? == detail.get("actual")?
            {
                return None;
            }
            Some(json!({"declaration":d["declaration"].as_str()?,"code":code}))
        })
        .collect()
}

pub(super) fn semantic_preservation(
    worker: &mut Worker,
    case: &Value,
    budget: u16,
) -> Result<Value, Fault> {
    let c: SemanticCase = decode(case)?;
    if !c.valid() {
        return Err(invalid());
    }
    let (original, before) = freeze(worker, &c.original, budget);
    let after = Check::compare(worker, original.clone(), &c.candidate, budget);
    let preserved = before.audited && after.preserved(&before);
    let mut valid = preserved;
    let mut unavailable = before.unavailable || after.unavailable;
    let mut expected = Vec::new();
    let mut observed = Vec::new();
    let mut reports = Vec::new();
    for mutation in c.mutations {
        let trial = Check::compare(worker, original.clone(), &mutation.source, budget);
        let changes = differences(&trial.report);
        valid &= trial.audited && changes.is_some();
        unavailable |= trial.unavailable;
        expected.push(json!({"differences":mutation.differences}));
        observed.push(json!({"differences":changes}));
        reports.push(trial.report);
    }
    let mut evidence = json!({});
    evidence["original"] = before.report;
    evidence["candidate"] = after.report;
    evidence["mutations"] = Value::Array(reports);
    Ok(result(
        json!({"statementPreserved":true,"mutations":expected}),
        json!({"statementPreserved":preserved,"mutations":observed}),
        evidence,
        valid,
        unavailable,
    ))
}

pub(super) fn regression(worker: &mut Worker, case: &Value, budget: u16) -> Result<Value, Fault> {
    let c: RegressionCase = decode(case)?;
    if !c.valid() {
        return Err(invalid());
    }
    // The failing proof supplies the independently interpreted statement,
    // never an inventory or an assumption for the corrected proof.
    let (original, failure) = freeze(worker, &c.failure, budget);
    let corrected = Check::compare(worker, original, &c.corrected, budget);
    let preserved = corrected.preserved(&failure);
    let valid = preserved && failure.report["verified"] == false;
    let expected =
        json!({"failure":c.expected,"corrected":{"state":"verified","statementPreserved":true}});
    let observed = json!({"failure":{"state":failure.report["state"],
        "diagnostics":diagnostic_inventory(&failure.report)},
        "corrected":{"state":corrected.report["state"],"statementPreserved":preserved}});
    let mut evidence = json!({});
    evidence["failure"] = failure.report;
    evidence["corrected"] = corrected.report;
    Ok(result(
        expected,
        observed,
        evidence,
        valid,
        failure.unavailable || corrected.unavailable,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inventory_requires_exact_maps() {
        let inventory = json!({"identity":{"axioms":[],"dependencies":[]}});
        let delta = json!({"identity":{"added":[],"removed":[]}});
        let case = json!({"original":"A","candidate":"B","expected":{
            "before":inventory,"after":inventory,"axiomDelta":delta,"dependencyDelta":delta}});
        let parsed: DependencyCase = decode(&case).unwrap();
        assert!(parsed.expected.valid());
        for (path, value) in [
            ("/expected/after", json!({})),
            (
                "/expected/before/identity/axioms",
                json!(["propext", "propext"]),
            ),
            (
                "/expected/dependencyDelta/identity/removed",
                json!(["b", "a"]),
            ),
        ] {
            let mut damaged = case.clone();
            *damaged.pointer_mut(path).unwrap() = value;
            assert!(!decode::<DependencyCase>(&damaged).unwrap().expected.valid());
        }
        for path in ["/expected/before/identity", "/expected/axiomDelta/identity"] {
            let mut damaged = case.clone();
            *damaged.pointer_mut(path).unwrap() = json!([[], []]);
            assert!(decode::<DependencyCase>(&damaged).is_err());
        }
        let mut damaged = case.clone();
        damaged["expected"]
            .as_object_mut()
            .unwrap()
            .remove("axiomDelta");
        assert!(decode::<DependencyCase>(&damaged).is_err());
        let mut observation = case["expected"].clone();
        observation["after"]["identity"]["dependencies"] = json!(["unanticipated"]);
        let issue = result(
            case["expected"].clone(),
            observation.clone(),
            json!({}),
            true,
            false,
        );
        assert_eq!(issue["passed"], false);
        assert_eq!(issue["observed"], observation);
    }

    #[test]
    fn mutations_require_typed_differences() {
        // These data exercise the diagnostic projection only. A real case
        // also requires the independent, freshly audited candidate proof.
        let label = json!({"declaration":"law","code":"claim.changed"});
        let case = json!({"original":"A","candidate":"B",
            "mutations":[{"source":"C","differences":[label]}]});
        assert!(decode::<SemanticCase>(&case).unwrap().valid());
        let mut invalid = case.clone();
        invalid["mutations"][0]["source"] = json!("");
        assert!(!decode::<SemanticCase>(&invalid).unwrap().valid());
        invalid = case.clone();
        invalid["mutations"][0]["skip"] = json!(true);
        assert!(decode::<SemanticCase>(&invalid).is_err());
        invalid = case.clone();
        invalid["mutations"] = json!([case["mutations"][0], case["mutations"][0]]);
        assert!(!decode::<SemanticCase>(&invalid).unwrap().valid());
        let mut entry = label.clone();
        entry["detail"] = json!({"code":"correspondence.mismatch","path":"typeExpr.body.index",
            "expected":0,"actual":1});
        let mut report = json!({"verified":false,"state":"rejected","statementPreserved":false,
            "diagnostics":[entry],"comparison":{"corresponds":false,"differences":[entry]}});
        assert_eq!(differences(&report), Some(vec![label]));
        for reason in [
            json!({"code":"proof.hole"}),
            json!({"code":"claim.unchecked"}),
            json!({"code":"claim.changed","declaration":"law"}),
        ] {
            report["comparison"]["differences"] = json!([reason]);
            report["diagnostics"] = json!([reason]);
            assert!(differences(&report).is_none());
        }
    }

    #[test]
    fn regression_keeps_exact_failure_ranges() {
        let source = "lemma original\nlet n : ℕ\nshow n = n\nproof\nby ?gap\nend";
        let a = source.find("?gap").unwrap();
        let expected = json!([{"code":"proof.hole","span":[a,a+4]}]);
        let mut case = json!({"failure":source,"corrected":source.replace("?gap","reflexivity"),
            "expected":{"state":"incomplete","diagnostics":expected}});
        let parsed: RegressionCase = decode(&case).unwrap();
        assert!(parsed.valid());
        let failed = completion::inspect(source, UNIT, 512);
        let fixed = completion::inspect(&parsed.corrected, UNIT, 512);
        assert_eq!(failed["state"], "incomplete");
        assert_eq!(json!(diagnostic_inventory(&failed)), expected);
        assert_eq!(fixed["state"], "pending");
        assert_eq!(fixed["verified"], false);
        let mut nested = json!({"diagnostics":[{"code":"rejected","stage":"first",
            "diagnostics":[{"severity":"warning"},{"severity":"error","span":[46,68]}]}]});
        assert_eq!(
            json!(diagnostic_inventory(&nested)),
            json!([{"code":"proof.rejected","span":[46,68]}])
        );
        nested["diagnostics"][0]["diagnostics"][1]["span"] = Value::Null;
        assert!(diagnostic_inventory(&nested).is_none());
        nested["diagnostics"][0]["diagnostics"][1]["severity"] = json!("warning");
        assert!(diagnostic_inventory(&nested).is_none());
        let split = source.find('ℕ').unwrap() + 1;
        case["expected"]["diagnostics"][0]["span"] = json!([split, a]);
        assert!(!decode::<RegressionCase>(&case).unwrap().valid());
        case["expected"]["diagnostics"][0]["span"] = json!([a, a + 4]);
        case["expected"]["diagnostics"][0]["evidence"] = json!("trusted");
        assert!(decode::<RegressionCase>(&case).is_err());
        let missing = result(expected.clone(), expected, failed, false, true);
        assert_eq!(missing["passed"], false);
        assert_eq!(missing["unavailable"], true);
        assert_eq!(missing["evidence"]["state"], "incomplete");
    }
}
