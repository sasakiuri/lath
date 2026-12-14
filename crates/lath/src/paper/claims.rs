//! Per-declaration proof state. The paper linker supplies immutable source,
//! scope and dependency identities. Only the live completion service can
//! confer evidence, even on a definition or a previously rendered claim.
pub(crate) mod projection;
#[cfg(test)]
mod tests;

use super::Unit;
use crate::{completion, worker::Worker, Error};
use projection::Declaration;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashSet};

fn invalid() -> Error {
    Error::new(0, "paper.claim: inconsistent declaration or dependency")
}

fn issue(row: &mut Value, state: &str, diagnostic: Value) {
    row["diagnostics"].as_array_mut().unwrap().push(diagnostic);
    let priority = |state| match state {
        "rejected" => 3,
        "incomplete" => 2,
        "unavailable" => 1,
        _ => 0,
    };
    if priority(state) > priority(row["state"].as_str().unwrap_or_default()) {
        row["state"] = json!(state);
    }
}

fn initial(
    declarations: &[Declaration],
    index: usize,
    previous: &BTreeMap<String, Value>,
) -> Value {
    let d = &declarations[index];
    let axioms = d
        .closure
        .iter()
        .copied()
        .chain([index])
        .map(|j| &declarations[j])
        .filter(|dep| dep.form == "axiom")
        .map(|dep| dep.id)
        .collect::<Vec<_>>();
    let mut row = json!({
        "id":d.id,"unit":d.unit.name,"path":d.unit.path,"name":d.name,"form":d.form,
        "revision":d.unit.link["revision"],"source":d.source,
        "state":"unchecked","verified":false,"axioms":axioms,
        "dependencies":d.row["dependencies"],"closure":d.row["closure"],
        "diagnostics":[],"holes":[],"projection":null,"proof":null
    });
    if d.form == "axiom" {
        row["authorized"] = json!(d.authorized);
        row["state"] = json!("axiom");
        if !d.authorized {
            row["diagnostics"] = json!([{"code":"axiom.unapproved","id":d.id,"span":d.source}]);
        }
        return row;
    }
    if d.form == "conjecture" {
        row["state"] = json!("conjecture");
        return row;
    }
    for &j in &d.closure {
        let dependency = &declarations[j];
        let (state, code) = match previous[dependency.id]["state"].as_str() {
            Some("verified" | "conditional") => continue,
            Some("axiom") if dependency.authorized => continue,
            Some("axiom") => ("rejected", "axiom.unapproved"),
            Some("incomplete") => ("incomplete", "proof.incomplete_dependency"),
            Some("rejected" | "conjecture") => ("rejected", "proof.rejected_dependency"),
            _ => ("unavailable", "paper.dependency_unavailable"),
        };
        issue(
            &mut row,
            state,
            json!({"code":code,"dependency":dependency.id}),
        );
    }
    // A blocked dependency must not hide an author's hole or turn it into
    // an axiom. Retain the source diagnostics even without a running worker.
    for error in d.unit.resolution["diagnostics"]
        .as_array()
        .into_iter()
        .flatten()
    {
        let Some(start) = error["span"][0].as_u64() else {
            continue;
        };
        if !(d.source[0]..d.source[1]).contains(&(start as usize)) {
            continue;
        }
        match error["code"].as_str() {
            Some("proof.hole") => {
                issue(&mut row, "incomplete", error.clone());
                let reason = format!("reason:{}", error["origin"].as_str().unwrap_or_default());
                if let Some(hole) = d.unit.resolution["obligations"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .find(|o| o["reason"] == reason)
                {
                    let mut detail = hole.clone();
                    detail["span"] = error["span"].clone();
                    row["holes"].as_array_mut().unwrap().push(detail);
                }
            }
            Some("proof.duplicate_hole") => issue(&mut row, "rejected", error.clone()),
            _ => (),
        }
    }
    row
}

// A local assumption used to transport a cited closed claim is available
// only to the corresponding written references. Automatic search in the
// original manuscript could not silently cite a previous closed theorem.
fn inferred_premise(report: &Value, prefix: &str) -> bool {
    let introduced = report["resolution"]["mir"]["nodes"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|n| {
            n["kind"] == "binder" && n["name"].as_str().is_some_and(|s| s.starts_with(prefix))
        })
        .filter_map(|n| n["id"].as_str())
        .collect::<HashSet<_>>();
    report["derivations"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|t| t["links"].as_array().into_iter().flatten())
        .any(|l| {
            l["source"]
                .as_str()
                .is_some_and(|id| introduced.contains(id))
        })
}

fn check(
    row: &mut Value,
    worker: Option<&mut Worker>,
    declarations: &[Declaration],
    index: usize,
    budget: u16,
    prefix: &str,
) {
    let d = &declarations[index];
    let Some(projection) = projection::build(declarations, index, prefix) else {
        issue(
            row,
            "unavailable",
            json!({"code":"paper.unsupported_projection"}),
        );
        return;
    };
    let source = &projection.source;
    let proof = match worker {
        Some(w) => completion::verify(w, source, d.id, budget),
        None => completion::inspect(source, d.id, budget),
    };
    row["projection"] = json!({"source":source,"origins":projection.origins});
    row["diagnostics"] = proof["diagnostics"].clone();
    for diagnostic in row["diagnostics"].as_array_mut().into_iter().flatten() {
        diagnostic["location"] = json!("projection");
    }
    match proof["state"].as_str() {
        Some("rejected" | "incomplete" | "unavailable") => row["state"] = proof["state"].clone(),
        Some("pending") => issue(
            row,
            "unavailable",
            json!({"code":"paper.backend_unavailable"}),
        ),
        Some("verified")
            if proof["verified"] == true
                && proof["completion"]["evidence"] == "checked"
                && proof["completion"]["declarations"]
                    .as_array()
                    .is_some_and(|v| {
                        v.len() == projection.origins.len()
                            && v.iter()
                                .zip(&projection.origins)
                                .all(|(decl, origin)| decl["name"] == origin["name"])
                    }) =>
        {
            if inferred_premise(&proof, &projection.prefix) {
                issue(row, "unavailable", json!({"code":"paper.implicit_premise"}));
            } else if row["axioms"] == json!([]) {
                row["state"] = json!("verified");
                row["verified"] = json!(true);
            } else {
                row["state"] = json!("conditional");
            }
        }
        _ => issue(row, "unavailable", json!({"code":"paper.missing_evidence"})),
    }
    row["proof"] = proof;
}

pub(crate) fn assess(
    mut worker: Option<&mut Worker>,
    units: &[Unit],
    approvals: &[(&str, &str)],
    budget: u16,
) -> Result<BTreeMap<String, Value>, Error> {
    let declarations = projection::catalog(units, approvals)?;
    let prefix = (0..128)
        .map(|i| format!("LathPaper{i}X"))
        .find(|p| units.iter().all(|u| !u.source.contains(p)))
        .ok_or_else(invalid)?;
    let mut results = BTreeMap::new();
    for (i, d) in declarations.iter().enumerate() {
        let mut row = initial(&declarations, i, &results);
        if row["state"] == "unchecked" {
            check(
                &mut row,
                worker.as_deref_mut(),
                &declarations,
                i,
                budget,
                &prefix,
            );
        }
        results.insert(d.id.to_owned(), row);
    }
    Ok(results)
}
