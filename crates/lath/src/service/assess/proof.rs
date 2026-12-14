//! Reconcile the service's local proof plan, independent interpretations,
//! kernel replays and dependency inventories before publishing any pass.
use super::{array, missing, require, text, Result};
use crate::{baseline, closure, completion, core_compare, evidence, settings::sha256, target_mir};
use serde_json::{json, Value};

pub(super) struct Outcome {
    pub compiled: bool,
    pub verified: bool,
    pub exit: u8,
}

pub(super) fn inspect(report: &Value, source: &str, unit: &str, budget: u16) -> Result<Outcome> {
    let local = completion::inspect(source, unit, budget);
    let verified = report["verified"].as_bool().ok_or_else(missing)?;
    let exit = match text(&report["state"])? {
        "verified" if verified => 0,
        "rejected" | "incomplete" if !verified => 1,
        "unavailable" if !verified => 3,
        _ => return Err(missing()),
    };
    require(
        report["revision"] == sha256(source.as_bytes())
            && report["unit"] == unit
            && report["resolution"] == local["resolution"]
            && report["completion"]["budget"] == budget
            && array(&report["diagnostics"])?.is_empty() == verified,
    )?;
    let compiled = local["state"] == "pending"
        && local["resolution"]["complete"] == true
        && local["diagnostics"] == json!([])
        && local["emission"]["code"].is_string()
        && !array(&local["emission"]["names"])?.is_empty()
        && array(&local["completion"]["entries"])?.iter().all(|e| {
            e["status"] == "candidate"
                && e["term"].is_string()
                && e.get("residual") == Some(&Value::Null)
                && e.get("blockedOn") == Some(&Value::Null)
        });
    if verified {
        require(
            compiled
                && local["emission"] == report["emission"]
                && local["derivations"] == report["derivations"],
        )?;
        super::super::repair::audited(report, unit, source).map_err(|_| missing())?;
        interpretations(report, source)?;
        obligations(report, local)?;
    }
    Ok(Outcome {
        compiled,
        verified,
        exit,
    })
}

// Confirm the actual code, root ordering and comparison against the two
// independent readings. The endpoint audit alone does not bind its baseline.
fn interpretations(report: &Value, source: &str) -> Result<()> {
    let frozen = &report["baseline"];
    let audit = &report["audit"];
    let comparison = &audit["comparison"];
    let digest = sha256(text(&report["emission"]["code"])?.as_bytes());
    let targets = baseline::interpret(source).map_err(|_| missing())?;
    let resolved = target_mir::render(&report["resolution"]).map_err(|_| missing())?;
    require(
        !targets.is_empty()
            && frozen["version"] == 2
            && frozen["targets"] == json!(targets)
            && frozen["environment"].is_object()
            && frozen["environment"] == comparison["environment"]
            && comparison["first"] == digest
            && comparison["second"] == digest
            && comparison["openHoles"] == json!([])
            && audit["policy"]
                == json!({"foundation":["Classical.choice","Quot.sound","propext"],"additional":[]})
            && targets.len() == resolved.len(),
    )?;
    let mut previous = None;
    for (stage, record) in [
        ("baseline", &frozen["original"]),
        ("resolved", &frozen["resolved"]),
        ("first", &report["first"]),
        ("second", &report["second"]),
    ] {
        let request = &record["request"];
        let id = request["id"].as_u64().ok_or_else(missing)?;
        let params = &request["params"];
        let result = &record["result"];
        require(
            previous.is_none_or(|n| n < id)
                && request["method"] == "verify"
                && request["version"] == 2
                && params["closure"] == 1
                && params["names"] == report["emission"]["names"]
                && result["status"] == "accepted"
                && array(&result["declarations"])?.len() == targets.len(),
        )?;
        previous = Some(id);
        if matches!(stage, "baseline" | "resolved") {
            let lines = if stage == "baseline" {
                &targets
            } else {
                &resolved
            };
            let lines = lines
                .iter()
                .map(|t| t.code.as_str())
                .collect::<Vec<_>>()
                .join("\n");
            require(params["code"] == format!("import Mathlib.Data.Real.Basic\n\n{lines}\n"))?;
            evidence::validate_result(result, params).map_err(|_| missing())?;
            require(
                closure::inventories(result).map_err(|_| missing())? == audit["inventories"][stage],
            )?;
        }
        if stage != "baseline" {
            let original = &frozen["original"]["result"];
            for (i, target) in targets.iter().enumerate() {
                core_compare::compare(
                    &original["declarations"][i],
                    &result["declarations"][i],
                    &target.kind,
                    stage != "resolved",
                )
                .map_err(|_| missing())?;
            }
            for helper in array(&original["auxiliaryEvidence"])? {
                let other = array(&result["auxiliaryEvidence"])?
                    .iter()
                    .find(|d| d["name"] == helper["name"])
                    .ok_or_else(missing)?;
                core_compare::compare_auxiliary(helper, other).map_err(|_| missing())?;
            }
        }
    }
    let roots = audit["inventories"]["first"]
        .as_object()
        .ok_or_else(missing)?;
    let delta = audit["delta"].as_object().ok_or_else(missing)?;
    let unchanged = json!({"added":[],"removed":[]});
    require(
        roots.keys().eq(delta.keys())
            && delta
                .values()
                .all(|d| d["axioms"] == unchanged && d["dependencies"] == unchanged),
    )?;
    let first = report["first"]["result"].as_object().ok_or_else(missing)?;
    let second = report["second"]["result"].as_object().ok_or_else(missing)?;
    require(
        first.len() == second.len()
            && first
                .iter()
                .all(|(k, v)| k == "timingsNs" || second.get(k) == Some(v)),
    )
}

fn obligations(report: &Value, mut local: Value) -> Result<()> {
    // Candidate order includes the two obligations of a since step. Use
    // exact rows, not a set of reason labels or merely a count of holes.
    let expected = &mut local["completion"];
    expected["evidence"] = json!("checked");
    for row in expected["entries"].as_array_mut().ok_or_else(missing)? {
        row["status"] = json!("checked");
    }
    let core = array(&report["first"]["result"]["declarations"])?;
    let declarations = expected["declarations"]
        .as_array_mut()
        .ok_or_else(missing)?;
    require(declarations.len() == core.len())?;
    for (i, (row, decl)) in declarations.iter_mut().zip(core).enumerate() {
        let name = text(&decl["name"])?;
        let inventory = &report["audit"]["inventories"]["first"][name];
        require(row["name"] == name && inventory["axioms"] == decl["axioms"])?;
        row["index"] = json!(i);
        row["term"] = decl["bodyExpr"]["root"].clone();
        row["instances"] = decl["instances"].clone();
        row["axioms"] = inventory["axioms"].clone();
        row["dependencies"] = inventory["dependencies"].clone();
    }
    require(*expected == report["completion"])
}
