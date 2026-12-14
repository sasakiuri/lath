//! Project tests are observations on a frozen input. Even an inventory in
//! which every observation passed grants no verification status.
mod comparison;
mod controls;
mod inventory;
mod sampling;

use super::{packages, select::items, sha256, Call, Fault, Params, Session, Worker};
use crate::{
    completion,
    paper::{claims, Unit},
    settings,
    worker::Unique,
    Error,
};
use inventory::{Case, Run};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

impl Session {
    pub(super) fn test_directory(
        &mut self,
        call: &mut Call,
        p: &Params,
        path: &Path,
    ) -> Result<Value, Fault> {
        let (root, receipt) = packages::project_input(path, self.root.as_deref(), p.budget)?;
        call.receipt = receipt;
        let stale = p
            .snapshot
            .as_ref()
            .is_some_and(|s| call.receipt["snapshot"] != *s);
        // A project without a manuscript has no revision map for a v2
        // response. A stale precondition must not expose a partial identity.
        if call.receipt["revisions"]
            .as_object()
            .is_none_or(|items| items.is_empty())
        {
            call.receipt = Value::Null;
        }
        if stale {
            return Err(Fault::new("edit.conflict", "The project snapshot is stale"));
        }
        if call.receipt.is_null() {
            return Err(Fault::new("package.empty", "Expected a manuscript"));
        }
        let outcome = self.test_project(call, &root);
        let current = packages::project_input(path, self.root.as_deref(), p.budget)?;
        if current.0 != root || current.1 != call.receipt {
            return Err(Fault::new(
                "edit.conflict",
                "The project changed during tests",
            ));
        }
        outcome
    }

    pub(super) fn test_file(
        &mut self,
        call: &Call,
        p: &Params,
        file: Option<&Path>,
    ) -> Result<Value, Fault> {
        if !call.unit.ends_with(".lath") {
            return Err(Fault::params("Expected a Lath manuscript"));
        }
        if call.receipt["mode"] == "project" {
            let root = match file {
                Some(path) => settings::resolve(path, self.root.as_deref(), p.budget)?.root,
                None => self
                    .root
                    .clone()
                    .ok_or_else(|| Fault::params("Missing project root"))?,
            };
            return self.test_project(call, &root);
        }
        let budget = budget(call)?;
        let proof = completion::verify(self.worker()?, &call.source, &call.unit, budget);
        let declared = items(&proof["resolution"]["declarations"]);
        if declared.is_empty() {
            return Err(Fault::new("test.empty", "No declarations for proof tests"));
        }
        let verified = super::repair::audited(&proof, &call.unit, &call.source).is_ok();
        let mut run = Run::new(call);
        let digest = inventory::digest(&proof);
        for declaration in declared {
            let name = declaration["name"].as_str().ok_or_else(missing)?;
            let checked = items(&proof["completion"]["declarations"])
                .iter()
                .find(|row| row["name"] == name);
            let passed = verified && checked.is_some();
            let case = Case::derived(name, &call.unit, &call.receipt)?;
            let unavailable =
                proof["state"] == "unavailable" || (proof["verified"] == true && !passed);
            let result = json!({"passed":passed,"unavailable":unavailable,"expected":{"name":name,"verified":true},
                "observed":{"name":name,"verified":passed,"state":proof["state"]},
                "evidence":{"documentSha256":digest,"declaration":checked},"diagnostics":proof["diagnostics"]});
            run.record(case, Ok(result))?;
        }
        let mut result = run.finish()?;
        result["document"] = proof;
        Ok(result)
    }

    pub(super) fn test_project(&mut self, call: &Call, root: &Path) -> Result<Value, Fault> {
        let budget = budget(call)?;
        let worker = self.worker()?;
        packages::with_cases(root, |linked, mut views, executable, resources| {
            if !worker.bound_to(executable) {
                return Err(Error::new(0, "package.environment: inactive test worker"));
            }
            for key in [
                "manifestSha256",
                "lockSha256",
                "environmentSha256",
                "revisions",
                "inputs",
            ] {
                if linked[key].is_null() || linked[key] != call.receipt[key] {
                    return Err(Error::new(0, "package.changed: test snapshot"));
                }
            }
            let settings = &call.receipt["settings"];
            let mut active = linked["settings"].clone();
            active["budgetOverride"] = settings["budgetOverride"].clone();
            active["budget"] = json!(budget);
            if &active != settings {
                return Err(Error::new(0, "package.changed: test settings"));
            }
            let mut run = Run::new(call);
            let expected;
            if let Some(paths) = settings["testCases"].as_array() {
                let cases = match cases(paths, resources, &call.receipt) {
                    Ok(cases) => cases,
                    Err(fault) => return Ok(Err(fault)),
                };
                expected = cases.iter().map(|c| c.id.clone()).collect::<Vec<_>>();
                for case in cases {
                    let outcome = dispatch(worker, &case, budget);
                    if let Err(fault) = run.record(case, outcome) {
                        return Ok(Err(fault));
                    }
                }
            } else {
                let mut units = Vec::new();
                for link in items(&linked["modules"]) {
                    let name = link["name"].as_str().unwrap_or_default();
                    let path = link["path"].as_str().unwrap_or_default();
                    let (source, resolution) = views
                        .remove(name)
                        .ok_or_else(|| Error::new(0, "package.changed: missing test source"))?;
                    if call.receipt["revisions"][path] != sha256(source.as_bytes()) {
                        return Err(Error::new(0, "package.changed: test source"));
                    }
                    units.push(Unit {
                        name: name.to_string(),
                        path: path.to_string(),
                        source,
                        resolution,
                        link: link.clone(),
                    });
                }
                let mut reports = claims::assess(Some(worker), &units, &[], budget)?;
                let catalog = claims::projection::catalog(&units, &[])?;
                expected = catalog.iter().map(|d| d.id.to_owned()).collect::<Vec<_>>();
                for declaration in catalog {
                    let id = declaration.id;
                    let case = match Case::derived(id, &declaration.unit.path, &call.receipt) {
                        Ok(case) => case,
                        Err(fault) => return Ok(Err(fault)),
                    };
                    let Some(report) = reports.remove(id) else {
                        return Ok(Err(missing()));
                    };
                    let passed = report["verified"] == true
                        && report["state"] == "verified"
                        && report["axioms"] == json!([])
                        && report["projection"]["source"]
                            .as_str()
                            .is_some_and(|source| {
                                super::repair::audited(&report["proof"], id, source).is_ok()
                            });
                    let unavailable =
                        report["state"] == "unavailable" || (report["verified"] == true && !passed);
                    let result = json!({"passed":passed,"unavailable":unavailable,
                        "expected":{"name":id,"verified":true},"observed":{"name":id,"verified":passed,"state":report["state"]},
                        "diagnostics":report["diagnostics"],"evidence":report});
                    if let Err(fault) = run.record(case, Ok(result)) {
                        return Ok(Err(fault));
                    }
                }
                if !reports.is_empty() {
                    return Ok(Err(missing()));
                }
            }
            if !worker.bound_to(executable) {
                return Err(Error::new(0, "package.environment: revoked test worker"));
            }
            Ok(run.finish().and_then(|result| {
                if !items(&result["cases"])
                    .iter()
                    .map(|c| c["id"].as_str())
                    .eq(expected.iter().map(|id| Some(id.as_str())))
                {
                    return Err(missing());
                }
                Ok(result)
            }))
        })?
    }
}

fn missing() -> Fault {
    Fault::unavailable("evidence.missing", "Incomplete test evidence")
}

fn budget(call: &Call) -> Result<u16, Fault> {
    call.receipt["settings"]["budget"]
        .as_u64()
        .filter(|&b| b <= 4096)
        .map(|n| n as u16)
        .ok_or_else(missing)
}

// Decode the complete inventory before evaluating any case. No command,
// script, path or imported library can be selected by a JSON field.
fn cases(
    paths: &[Value],
    resources: &BTreeMap<String, Vec<u8>>,
    receipt: &Value,
) -> Result<Vec<Case>, Fault> {
    let mut cases = Vec::new();
    let mut seen = BTreeSet::new();
    for path in paths {
        let path = path.as_str().ok_or_else(missing)?;
        let bytes = resources
            .get(path)
            .ok_or_else(|| Fault::new("test.missing", format!("Missing test file {path}")))?;
        let file_digest = sha256(bytes);
        if receipt["inputs"][path] != file_digest {
            return Err(missing());
        }
        let invalid = || {
            Fault::new(
                "test.invalid",
                format!("Invalid versioned test file {path}"),
            )
        };
        let Unique(mut doc) = serde_json::from_slice(bytes).map_err(|_| invalid())?;
        if doc["version"] != 1 || doc.as_object().is_none_or(|m| m.len() != 2) {
            return Err(invalid());
        }
        let Value::Array(rows) = doc["cases"].take() else {
            return Err(invalid());
        };
        if rows.is_empty() {
            return Err(Fault::new("test.empty", format!("No tests in {path}")));
        }
        if cases.len() + rows.len() > 256 {
            return Err(Fault::new("test.limit", "At most 256 declared cases"));
        }
        for row in rows {
            let case = Case::parse(row, path, &file_digest)?;
            if !seen.insert(case.id.clone()) {
                return Err(Fault::new(
                    "test.duplicate",
                    format!("Duplicate test {}", case.id),
                ));
            }
            cases.push(case);
        }
    }
    Ok(cases)
}

fn dispatch(worker: &mut Worker, case: &Case, budget: u16) -> Result<Value, Fault> {
    let input = &case.input;
    match case.class.as_str() {
        "proof" => proof(worker, input, budget),
        "property" => sampling::property(worker, input, budget),
        "counterexample" => sampling::counterexample(worker, input, budget),
        "rejection" => controls::rejection(worker, input, budget),
        "roundTrip" => controls::round_trip(worker, input, budget),
        "performance" => controls::performance(worker, input, budget),
        "regression" => comparison::regression(worker, input, budget),
        "axiomDependency" => comparison::axiom_dependency(worker, input, budget),
        "semanticPreservation" => comparison::semantic_preservation(worker, input, budget),
        _ => Err(Fault::new("test.invalid", "Unknown test class")),
    }
}

fn proof(worker: &mut Worker, input: &Value, budget: u16) -> Result<Value, Fault> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Proof {
        source: String,
        names: Vec<String>,
    }
    let invalid = || {
        Fault::new(
            "test.invalid",
            "Expected a manuscript and its ordered declaration names",
        )
    };
    let Proof { source, names } = serde_json::from_value(input.clone()).map_err(|_| invalid())?;
    if source.trim().is_empty()
        || names.is_empty()
        || names.iter().any(|s| s.trim().is_empty())
        || names.iter().collect::<BTreeSet<_>>().len() != names.len()
    {
        return Err(invalid());
    }
    let report = completion::verify(worker, &source, "Case.lath", budget);
    let all = super::repair::audited(&report, "Case.lath", &source).is_ok();
    let unavailable = report["state"] == "unavailable" || (report["verified"] == true && !all);
    let actual = items(&report["resolution"]["declarations"])
        .iter()
        .map(|d| &d["name"])
        .collect::<Vec<_>>();
    Ok(
        json!({"passed":all && json!(actual)==json!(names),"unavailable":unavailable,
        "expected":{"names":names,"verified":true},"observed":{"names":actual,"verified":all},
        "evidence":report,"diagnostics":report["diagnostics"]}),
    )
}

pub(super) use inventory::{classify, print};
