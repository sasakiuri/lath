//! Read-only exchange of a complete locked manuscript. Module metadata
//! cannot authorize any Lean declaration. Every comparison repeats the
//! closed import and kernel checks against the held project.

pub(crate) mod layout;

use crate::{conversion::natural, core_compare, modules::Package, packages, worker::Worker, Error};
use layout::Manuscript;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

type Result<T> = std::result::Result<T, Error>;

fn failure(code: &str, detail: &str) -> Error {
    Error::new(0, format!("project_conversion.{code}: {detail}"))
}

fn invalid() -> Error {
    failure("incomplete", "missing project or declaration evidence")
}

fn list(row: &Value) -> Result<&[Value]> {
    row.as_array().map(Vec::as_slice).ok_or_else(invalid)
}

// Only the Lean program is a proposed change. No fields in a submission
// may supply visibility, select files or confer verification status.
pub(crate) fn candidate<'a>(metadata: &Value, bundle: &'a Value) -> Result<&'a str> {
    let fields = metadata.as_object().ok_or_else(invalid)?;
    let malformed = || {
        failure(
            "metadata",
            "expected an exact module inventory and a Lean program",
        )
    };
    let offered = bundle.as_object().ok_or_else(malformed)?;
    if offered.len() != fields.len() + 1 {
        return Err(malformed());
    }
    for (k, v) in fields {
        if offered.get(k) != Some(v) {
            return Err(failure("metadata", k));
        }
    }
    bundle["lean"].as_str().ok_or_else(malformed)
}

fn checked(report: Value) -> Result<Value> {
    if report["status"] == "converted"
        && report["converted"] == true
        && report["verified"] == true
        && report["replay"]["completion"]["evidence"] == "checked"
    {
        return Ok(report);
    }
    let state = report["status"].as_str().unwrap_or("unavailable");
    Err(failure(state, &report["diagnostics"].to_string()))
}

fn imported(report: &Value) -> Result<&Value> {
    let input = match report["language"].as_str() {
        Some("lean") => &report["original"],
        Some("lath") => &report["import"],
        _ => return Err(invalid()),
    };
    let result = &input["evidence"]["result"];
    if input["status"] != "imported"
        || input["submitted"] != true
        || result["status"] != "accepted"
        || input["evidence"]["request"]["params"]["closure"] != 1
    {
        return Err(invalid());
    }
    Ok(result)
}

fn equivalent(original: &Value, replay: &Value) -> Result<()> {
    let (left, right) = (imported(original)?, imported(replay)?);
    for key in ["declarations", "auxiliaryEvidence"] {
        let (a, b) = (list(&left[key])?, list(&right[key])?);
        if a.len() != b.len() || (key == "declarations" && a.is_empty()) {
            return Err(failure("mismatch", key));
        }
        for (x, y) in a.iter().zip(b) {
            core_compare::replay(x, y, key == "auxiliaryEvidence")
                .map_err(|e| failure("mismatch", &e.to_string()))?;
        }
    }
    for key in ["closure", "axioms", "unapproved", "auxiliaries"] {
        if left[key].is_null() || left[key] != right[key] {
            return Err(failure("mismatch", key));
        }
    }
    Ok(())
}

fn inventory(modules: &Value, report: &Value) -> Result<Value> {
    let mut ordered = Vec::new();
    let mut names = BTreeMap::new();
    for unit in list(modules)? {
        for d in list(&unit["declarations"])? {
            let name = d["alias"].as_str().ok_or_else(invalid)?;
            if names
                .insert(name, d["id"].as_str().ok_or_else(invalid)?)
                .is_some()
            {
                return Err(invalid());
            }
            ordered.push(d);
        }
    }
    let core = imported(report)?;
    let rows = list(&core["declarations"])?;
    if rows.len() != ordered.len() || ordered.is_empty() {
        return Err(invalid());
    }
    let mut inventory = Vec::new();
    for (d, entry) in ordered.into_iter().zip(rows) {
        let name = d["alias"].as_str().ok_or_else(invalid)?;
        let id = d["id"].as_str().ok_or_else(invalid)?;
        let audit = &report["lowLevel"]["inventories"][name];
        if entry["name"] != name
            || entry["axioms"] != audit["axioms"]
            || !entry["instances"].is_object()
        {
            return Err(failure("inventory", id));
        }
        // Independently recover both direct and transitive project edges
        // from the checked Core. Library constants stay in the full audit.
        for (key, items) in [
            ("dependencies", &entry["dependencies"]),
            ("closure", &audit["dependencies"]),
        ] {
            let mut found = BTreeSet::new();
            for item in list(items)? {
                if let Some(target) = names.get(item.as_str().ok_or_else(invalid)?) {
                    found.insert(*target);
                }
            }
            if json!(found) != d[key] {
                return Err(failure("dependencies", &format!("{id}.{key}")));
            }
        }
        inventory.push(
            json!({"id":id,"alias":name,"dependencies":d["dependencies"],
            "closure":d["closure"],"instances":entry["instances"],"axioms":entry["axioms"]}),
        );
    }
    Ok(Value::Array(inventory))
}

struct Project<'a> {
    receipt: &'a Value,
    manuscript: Manuscript,
    packages: &'a [Package<'a>],
    book: Option<&'a [u8]>,
    budget: u16,
}

impl Project<'_> {
    fn check(&self, worker: &mut Worker, submitted: Option<&Value>) -> Result<Value> {
        let manuscript = &self.manuscript;
        let unit = "Projection";
        let budget = self.budget;
        let (conversion, comparison) = if let Some(bundle) = submitted {
            let lean = candidate(&manuscript.metadata, bundle)?;
            let comparison = checked(natural::compare(
                worker,
                lean,
                unit,
                &manuscript.projection,
                budget,
            ))?;
            let reading = checked(natural::from_lean(worker, lean, unit, budget))?;
            equivalent(&comparison, &reading)?;
            (reading, comparison)
        } else {
            (
                checked(natural::from_lath(
                    worker,
                    &manuscript.projection,
                    unit,
                    budget,
                ))?,
                Value::Null,
            )
        };
        let lean = if submitted.is_none() {
            &conversion["import"]["source"]
        } else {
            &conversion["original"]["source"]
        };
        let lean = lean.as_str().ok_or_else(invalid)?;
        let mut bundle = manuscript.metadata.clone();
        bundle["lean"] = json!(lean);
        let inventory = inventory(&bundle["modules"], &conversion)?;
        let recovered = manuscript.restore(
            self.receipt,
            self.packages,
            self.book,
            conversion["reconstructed"].as_str().ok_or_else(invalid)?,
        )?;
        // Re-linking alone is unchecked. Undoing transport names changed
        // scopes again, so submit the restored project for an independent
        // comparison with the imported program.
        let restored = checked(natural::compare(
            worker,
            lean,
            unit,
            &recovered.projection,
            budget,
        ))?;
        equivalent(&conversion, &restored)?;
        let mut result = json!({"version":1,"status":"converted","verified":true,"converted":true,
            "projection":manuscript.projection,"files":recovered.files});
        result["inventory"] = inventory;
        result["bundle"] = bundle;
        result["conversion"] = conversion;
        result["comparison"] = comparison;
        result["restored"] = restored;
        result["modules"] = recovered.modules;
        Ok(result)
    }
}

fn session<T>(
    root: &Path,
    worker: &mut Worker,
    consume: impl FnOnce(&Project<'_>, &mut Worker) -> Result<T>,
) -> Result<T> {
    let unavailable = || failure("unavailable", "worker absent or revoked");
    let (result, executable) =
        packages::with_project(root, |receipt, views, book, executable, packages| {
            if !worker.bound_to(executable) {
                return Err(unavailable());
            }
            let manuscript = Manuscript::new(&receipt, views, book)?;
            let budget = receipt["settings"]["budget"]
                .as_u64()
                .and_then(|n| u16::try_from(n).ok())
                .ok_or_else(invalid)?;
            let project = Project {
                receipt: &receipt,
                manuscript,
                packages,
                book,
                budget,
            };
            let result = consume(&project, worker)?;
            Ok((result, executable.to_owned()))
        })?;
    if !worker.bound_to(&executable) {
        return Err(unavailable());
    }
    Ok(result)
}

/// Export all modules, import the resulting Lean program, reconstruct and
/// recheck the linked project. This does not write project or lock files.
pub fn roundtrip(root: &Path, worker: &mut Worker) -> Result<Value> {
    session(root, worker, |project, worker| project.check(worker, None))
}

/// Validate a proposed bundle against a fresh, complete project snapshot.
/// The supplied Lean text passes the closed importer before any submission.
pub fn compare(root: &Path, worker: &mut Worker, bundle: &Value) -> Result<Value> {
    session(root, worker, |project, worker| {
        project.check(worker, Some(bundle))
    })
}

// Bound the accumulated evidence, even if every offered program verifies.
// Count serialized bytes without materializing a second copy of a report.
struct Capacity(usize);

impl std::io::Write for Capacity {
    fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
        self.0 = self
            .0
            .checked_sub(buffer.len())
            .ok_or_else(|| std::io::Error::other("batch limit"))?;
        Ok(buffer.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Check several independent proposals while holding the same project.
/// Neither a Lean verdict nor a reconstruction is reused between proposals.
/// Losing the session or the snapshot revokes the complete batch.
pub fn compare_many(
    root: &Path,
    worker: &mut Worker,
    bundles: &[Value],
) -> Result<Vec<Result<Value>>> {
    if bundles.is_empty() || bundles.len() > 64 {
        return Err(failure("limit", "expected 1 to 64 proposals"));
    }
    session(root, worker, |project, worker| {
        let mut capacity = Capacity(96 * 1024 * 1024);
        let mut responses = Vec::new();
        for bundle in bundles {
            let response = project.check(worker, Some(bundle));
            serde_json::to_writer(&mut capacity, &response)
                .map_err(|_| failure("limit", "batch evidence exceeds 96 MiB"))?;
            responses.push(response);
        }
        Ok(responses)
    })
}
