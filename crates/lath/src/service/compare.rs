//! Freeze the supplied original independently of the candidate. A claim
//! match proves neither the original proof nor the edited one.
use super::{select::items, Fault};
use crate::{
    closure, completion, core_compare, correspondence, evidence, lean_import, settings::sha256,
    worker::Worker,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;

#[derive(Clone)]
pub(super) struct Original {
    revision: String,
    lean: bool,
    claims: Result<Value, Value>,
    inventory: Option<Value>,
}

fn inventory(report: &Value) -> Option<Value> {
    (report["verified"] == true && report["audit"]["audited"] == true)
        .then(|| report["audit"]["inventories"]["first"].clone())
        .filter(|map| map.as_object().is_some_and(|m| !m.is_empty()))
}

// No inventory is different from an inventory with no axioms.
fn delta(before: Option<&Value>, after: Option<&Value>, field: &str) -> Option<Value> {
    let (old, new) = (before?.as_object()?, after?.as_object()?);
    let mut changes = json!({});
    for key in old.keys().chain(new.keys()).collect::<BTreeSet<_>>() {
        let list = |record: Option<&Value>| -> Option<BTreeSet<String>> {
            let Some(r) = record else {
                return Some(BTreeSet::new());
            };
            r[field]
                .as_array()?
                .iter()
                .map(|name| Some(name.as_str()?.to_owned()))
                .collect()
        };
        let a = list(old.get(key))?;
        let b = list(new.get(key))?;
        changes[key] = json!({"added":b.difference(&a).collect::<Vec<_>>(),"removed":a.difference(&b).collect::<Vec<_>>()});
    }
    Some(changes)
}

fn claims(worker: &mut Worker, source: &str, unit: &str, resolved: bool) -> Result<Value, Value> {
    let (targets, reply) = correspondence::claims(worker, source, unit, resolved)?;
    Ok(json!({"targets":targets,"request":reply.request(),"result":reply.result()}))
}

// First freeze the mathematical declarations. Only then may completion
// inspect the original proof for the optional dependency and axiom deltas.
pub(super) fn freeze(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    budget: u16,
) -> (Original, Value) {
    let revision = sha256(source.as_bytes());
    let expected = claims(worker, source, unit, false);
    let before = completion::verify(worker, source, unit, budget);
    let original = Original {
        revision,
        lean: false,
        claims: expected,
        inventory: inventory(&before),
    };
    (original, before)
}

fn imported(worker: &mut Worker, source: &str, unit: &str) -> Result<Original, Fault> {
    let mut baseline = lean_import::import(worker, source, unit);
    let revision = sha256(source.as_bytes());
    if baseline["status"] == "unsupported" {
        return Err(Fault::new(
            "syntax.unsupported",
            "Expected a supported Lean baseline",
        ));
    }
    if baseline["status"] != "imported" || baseline["revision"] != revision {
        return Ok(Original {
            revision,
            lean: true,
            inventory: None,
            claims: Err(json!({"code":baseline["status"],"diagnostics":baseline["diagnostics"]})),
        });
    }
    let mut record = baseline["evidence"].take();
    let inventory = closure::inventories(&record["result"]).ok();
    record["targets"] = Value::Array(
        items(&baseline["declarations"])
            .iter()
            .map(|d| {
                json!({
                    "name":d["name"],"kind":if d["kind"]=="def" {"def"}else{"theorem"},
                    "visibility":"public","span":d["span"]
                })
            })
            .collect(),
    );
    Ok(Original {
        revision,
        lean: true,
        claims: Ok(record),
        inventory,
    })
}

fn validate(record: &Value) -> Result<(), Value> {
    let request = &record["request"];
    let result = &record["result"];
    if request["version"] != 2
        || request["method"] != "verify"
        || request["params"]["closure"] != 1
        || request["id"].as_u64().is_none()
        || result["status"] != "accepted"
        || evidence::validate_result(result, &request["params"]).is_err()
    {
        return Err(json!({"code":"correspondence.incomplete"}));
    }
    Ok(())
}

fn identity(expected: &Value, actual: &Value) -> bool {
    ["name", "kind", "visibility"]
        .into_iter()
        .all(|k| expected[k].is_string() && expected[k] == actual[k])
}

fn difference(
    expected: &Value,
    actual: &Value,
    lean: bool,
    report: &Value,
) -> Result<Vec<Value>, Value> {
    validate(expected)?;
    validate(actual)?;
    let authored = items(&expected["targets"]);
    let candidate = items(&actual["targets"]);
    if authored.is_empty()
        || candidate.is_empty()
        || authored.len() != items(&expected["result"]["declarations"]).len()
        || candidate.len() != items(&actual["result"]["declarations"]).len()
    {
        return Err(json!({"code":"correspondence.incomplete"}));
    }
    let mut request = expected["request"]["id"]
        .as_u64()
        .ok_or_else(|| json!({"code":"correspondence.incomplete"}))?;
    for stage in [
        &report["baseline"]["original"],
        &report["baseline"]["resolved"],
        &report["first"],
        &report["second"],
        actual,
    ] {
        if stage.is_null() {
            continue;
        }
        let Some(next) = stage["request"]["id"].as_u64().filter(|id| *id > request) else {
            return Err(json!({"code":"correspondence.incomplete","path":"request.id"}));
        };
        request = next;
    }
    let checked = report["verified"] == true;
    if checked {
        for endpoint in [&report["first"], &report["second"]] {
            validate(endpoint)?;
            if items(&endpoint["result"]["declarations"]).len() != candidate.len() {
                return Err(json!({"code":"correspondence.incomplete"}));
            }
        }
    }
    let mut changes = Vec::new();
    for i in 0..authored.len().max(candidate.len()) {
        let a = &expected["targets"][i];
        let b = &actual["targets"][i];
        let target = if b.is_null() { a } else { b };
        let kind = target["kind"]
            .as_str()
            .ok_or_else(|| json!({"code":"correspondence.incomplete"}))?;
        let expected_core = &expected["result"]["declarations"][i];
        let actual_core = &actual["result"]["declarations"][i];
        let check = || -> Result<(), Value> {
            if !identity(a, b) {
                return Err(
                    json!({"code":"correspondence.mismatch","path":"identity","expected":a,"actual":b}),
                );
            }
            // Only the Lath side of a Lean comparison has an identity
            // theorem. Unwrap that carrier against the actual imported type.
            if lean {
                core_compare::compare(actual_core, expected_core, kind, true).map_err(
                    |mut d| {
                        let left = d["expected"].take();
                        d["expected"] = d["actual"].take();
                        d["actual"] = left;
                        d
                    },
                )?;
            } else {
                core_compare::compare(expected_core, actual_core, kind, false)?;
            }
            if checked {
                for endpoint in ["first", "second"] {
                    core_compare::compare(
                        actual_core,
                        &report[endpoint]["result"]["declarations"][i],
                        kind,
                        true,
                    )?;
                }
            }
            Ok(())
        };
        if let Err(detail) = check() {
            if detail["code"] != "correspondence.mismatch" {
                return Err(detail);
            }
            let code = if a["kind"] == "def" || b["kind"] == "def" {
                "definition.changed"
            } else {
                "claim.changed"
            };
            changes.push(
                json!({"code":code,"declaration":target["name"],"span":b["span"],
                "baselineSpan":a["span"],"detail":detail,"index":i}),
            );
        }
    }
    // Every helper lifted from a claim (including a theorem type) must
    // retain its owner and checked type. Endpoints can additionally contain
    // helpers used only by their proof scripts.
    let mut pairs = if lean {
        vec![(actual, expected)]
    } else {
        vec![(expected, actual), (actual, expected)]
    };
    if checked {
        pairs.extend([(actual, &report["first"]), (actual, &report["second"])]);
    }
    for (carrier, endpoint) in pairs {
        for row in items(&carrier["result"]["auxiliaryEvidence"]) {
            let target = items(&carrier["targets"])
                .iter()
                .find(|t| t["name"] == row["owner"])
                .ok_or_else(|| json!({"code":"correspondence.incomplete"}))?;
            let aux = items(&endpoint["result"]["auxiliaryEvidence"])
                .iter()
                .find(|n| n["name"] == row["name"]);
            let difference = aux
                .ok_or_else(|| {
                    json!({"code":"correspondence.mismatch",
                "path":"auxiliaryEvidence","expected":row["name"],"actual":null})
                })
                .and_then(|other| core_compare::compare_auxiliary(row, other));
            if let Err(detail) = difference {
                if detail["code"] != "correspondence.mismatch" {
                    return Err(detail);
                }
                let code = if target["kind"] == "def" {
                    "definition.changed"
                } else {
                    "claim.changed"
                };
                if !changes
                    .iter()
                    .any(|issue| issue["declaration"] == row["owner"])
                {
                    changes.push(json!({"code":code,"declaration":row["owner"],"detail":detail}));
                }
            }
        }
    }
    Ok(changes)
}

pub(super) fn apply(
    worker: &mut Worker,
    report: &mut Value,
    source: &str,
    unit: &str,
    original: Original,
) {
    let current = inventory(report);
    report["baselineRevision"] = json!(original.revision);
    report["axiomDelta"] = json!(delta(
        original.inventory.as_ref(),
        current.as_ref(),
        "axioms"
    ));
    report["dependencyDelta"] = json!(delta(
        original.inventory.as_ref(),
        current.as_ref(),
        "dependencies"
    ));
    let mut comparison = json!({"version":1,"baselineRevision":original.revision,
        "revision":sha256(source.as_bytes()),"baselineLean":original.lean,"verified":false});
    let compare = || -> Result<Vec<Value>, Value> {
        if report["unit"] != unit || report["revision"] != comparison["revision"] {
            return Err(json!({"code":"correspondence.incomplete"}));
        }
        comparison["expected"] = original.claims?;
        comparison["actual"] = claims(worker, source, unit, true)?;
        difference(
            &comparison["expected"],
            &comparison["actual"],
            original.lean,
            report,
        )
    };
    let issues = match compare() {
        Ok(changes) => {
            let same = changes.is_empty();
            report["statementPreserved"] = json!(same);
            report["definitionsPreserved"] =
                json!(!changes.iter().any(|d| d["code"] == "definition.changed"));
            comparison["corresponds"] = json!(same);
            comparison["differences"] = json!(changes);
            changes
        }
        Err(reason) => {
            report["statementPreserved"] = Value::Null;
            report["definitionsPreserved"] = Value::Null;
            comparison["corresponds"] = Value::Null;
            let negative = matches!(
                reason["code"].as_str(),
                Some("rejected" | "audit_failed" | "correspondence.source")
            );
            if !negative {
                report["state"] = json!("unavailable");
            }
            vec![json!({"code":"claim.unchecked","cause":reason})]
        }
    };
    if !issues.is_empty() {
        report["verified"] = json!(false);
        if report["state"] != "unavailable" {
            report["state"] = json!("rejected");
        }
        report["diagnostics"]
            .as_array_mut()
            .expect("completion diagnostics")
            .extend(issues);
    }
    report["comparison"] = comparison;
}

// The publication gate is stricter than a display projection. Require the
// complete records and recompute the relationship, including the deltas.
pub(super) fn consistent(before: &Value, after: &Value) -> bool {
    let comparison = &after["comparison"];
    let old = inventory(before);
    let new = inventory(after);
    comparison["baselineLean"] == false
        && comparison["corresponds"] == true
        && comparison["differences"] == json!([])
        && difference(&comparison["expected"], &comparison["actual"], false, after)
            .is_ok_and(|changes| changes.is_empty())
        && after["axiomDelta"] == json!(delta(old.as_ref(), new.as_ref(), "axioms"))
        && after["dependencyDelta"] == json!(delta(old.as_ref(), new.as_ref(), "dependencies"))
}

pub(super) fn against(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    baseline: &str,
    lean: bool,
    budget: u16,
) -> Result<Value, Fault> {
    let original = if lean {
        imported(worker, baseline, unit)?
    } else {
        let tree = crate::parser::parse(baseline, "document")?;
        if !tree.complete {
            return Err(Fault::new(
                "syntax.unsupported",
                "Expected a complete Lath baseline",
            ));
        }
        freeze(worker, baseline, unit, budget).0
    };
    let mut report = completion::verify(worker, source, unit, budget);
    apply(worker, &mut report, source, unit, original);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn absent_audit_is_not_an_empty_delta() {
        let left = json!({"theorem":{"axioms":[],"dependencies":["a"]}});
        let right = json!({"theorem":{"axioms":["propext"],"dependencies":["b"]}});
        assert!(delta(None, Some(&right), "axioms").is_none());
        assert!(delta(Some(&left), Some(&json!({"theorem":{}})), "axioms").is_none());
        assert_eq!(
            delta(Some(&left), Some(&right), "axioms").unwrap()["theorem"]["added"],
            json!(["propext"])
        );
        assert_eq!(
            delta(Some(&left), Some(&right), "dependencies").unwrap()["theorem"]["removed"],
            json!(["a"])
        );
    }

    #[test]
    fn declaration_visibility_and_order_are_semantic() {
        let target = json!({"kind":"theorem","name":"lemma1","visibility":"public"});
        for field in ["kind", "name", "visibility"] {
            let mut other = target.clone();
            other[field] = json!("different");
            assert!(!identity(&target, &other));
        }
        assert!(!identity(&target, &Value::Null));
    }
}
