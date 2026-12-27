//! Read-only assessment of the selected document or the entire locked project.
//! Reports originate here. There is no command accepting a stored verdict.
mod proof;
mod stages;

#[cfg(test)]
mod tests;

use super::{diagnostics, packages, select::items, sha256, Call, Fault, Session};
use crate::{
    completion,
    lint::Locations,
    paper::{self, claims, Unit},
    Error,
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

type Result<T> = std::result::Result<T, Fault>;

fn missing() -> Fault {
    Fault::unavailable(
        "evidence.missing",
        "Incomplete or inconsistent assessment evidence",
    )
}

fn require(condition: bool) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(missing())
    }
}

fn array(value: &Value) -> Result<&[Value]> {
    value.as_array().map(Vec::as_slice).ok_or_else(missing)
}

fn text(v: &Value) -> Result<&str> {
    v.as_str().filter(|s| !s.is_empty()).ok_or_else(missing)
}

fn budget(receipt: &Value) -> Result<u16> {
    let mut input = receipt.clone();
    let digest = input
        .as_object_mut()
        .ok_or_else(missing)?
        .remove("snapshot")
        .ok_or_else(missing)?;
    require(
        input["version"] == 1
            && digest == sha256(input.to_string().as_bytes())
            && input["settingsSha256"] == sha256(input["settings"].to_string().as_bytes()),
    )?;
    input["settings"]["budget"]
        .as_u64()
        .filter(|n| *n <= 4096)
        .map(|n| n as u16)
        .ok_or_else(missing)
}

fn record(call: &Call, work: u16) -> Value {
    let input = &call.receipt;
    let revision = if call.unit.is_empty() {
        &input["snapshot"]
    } else {
        &input["revisions"][&call.unit]
    };
    json!({"version":1,"mode":input["mode"],"receipt":input,"snapshot":input["snapshot"],
        "unit":call.unit,"revision":revision,"budget":work,"units":[],
        "document":null,"claims":{},"verified":false,"diagnostics":[]})
}

fn empty() -> Value {
    json!({"code":"proof.empty","message":"Expected at least one mathematical declaration","severity":"error"})
}

// The projected proof and all its internal identifiers stay intact. The
// diagnostics for a human use the original bytes and package-relative paths.
fn project_issues(units: &[Unit], reports: &BTreeMap<String, Value>) -> Result<Vec<Value>> {
    let catalog = claims::projection::catalog(units, &[])?;
    let by_id = catalog
        .iter()
        .map(|d| (d.id, d))
        .collect::<BTreeMap<_, _>>();
    if catalog.is_empty() {
        return Ok(vec![empty()]);
    }
    let mut out = vec![];
    for (index, d) in catalog.iter().enumerate() {
        let claim = reports.get(d.id).ok_or_else(missing)?;
        if claim["state"] == "verified" {
            continue;
        }
        let start = out.len();
        for diagnostic in array(&claim["diagnostics"])? {
            if diagnostic["location"] != "projection" {
                let mut row = diagnostic.clone();
                row["file"] = json!(d.unit.path);
                row["revision"] = d.unit.link["revision"].clone();
                row["declaration"] = json!(d.name);
                if row["span"].is_null() {
                    row["span"] = json!(d.source);
                }
                out.push(row);
            }
        }
        if claim["proof"].is_object() {
            let projection = &claim["projection"];
            let source = text(&projection["source"])?;
            let origins = array(&projection["origins"])?;
            let (_, prior) = origins.split_last().ok_or_else(missing)?;
            let locations =
                Locations::new(&catalog, index, source, origins).map_err(|_| missing())?;
            let proof = &claim["proof"];
            for mut row in diagnostics_for(proof, source)? {
                if locations
                    .locate(d.unit, &mut row, prior, &by_id)
                    .map_err(|_| missing())?
                {
                    locations.display(d.unit, &mut row).map_err(|_| missing())?;
                    out.push(row);
                }
            }
        }
        if start == out.len() {
            let code = match claim["state"].as_str() {
                Some("conjecture") => "proof.conjecture",
                Some("unavailable") => "evidence.missing",
                Some("incomplete") => "proof.incomplete",
                _ => "proof.rejected",
            };
            out.push(json!({"code":code,"file":d.unit.path,"revision":d.unit.link["revision"],
                "span":d.source,"declaration":d.name,"message":"No unconditional proof for this declaration"}));
        }
    }
    Ok(out)
}

fn diagnostics_for(proof: &Value, source: &str) -> Result<Vec<Value>> {
    if array(&proof["diagnostics"])?.is_empty() {
        return Ok(vec![]);
    }
    let mut located = json!({"diagnostics":proof["diagnostics"],
        "resolution":proof["resolution"],"completion":proof["completion"],"revision":proof["revision"]});
    diagnostics::locate(&mut located, source);
    let mut out = Vec::new();
    for issue in array(&located["diagnostics"])? {
        let mut row = issue.clone();
        // Keep nested worker locations in the original report and translate
        // their mapped source ranges individually in the user-facing view.
        row.as_object_mut()
            .ok_or_else(missing)?
            .remove("diagnostics");
        out.push(row);
        out.extend(items(&issue["diagnostics"]).iter().cloned());
    }
    Ok(out)
}

impl Session {
    pub(super) fn assessment(&mut self, call: &Call, root: Option<&Path>) -> Result<Value> {
        let receipt = &call.receipt;
        let work = budget(receipt)?;
        let Some(root) = root else {
            let mut report = record(call, work);
            require(
                receipt["mode"] == "standalone"
                    && report["revision"] == sha256(call.source.as_bytes()),
            )?;
            let proof = completion::verify(self.worker()?, &call.source, &call.unit, work);
            let mut diagnostics = diagnostics_for(&proof, &call.source)?;
            if items(&proof["resolution"]["declarations"]).is_empty() {
                diagnostics.push(empty());
            }
            for row in &mut diagnostics {
                row["file"] = json!(call.unit);
                row["revision"] = report["revision"].clone();
            }
            report["units"] = json!([{"name":call.unit,"path":call.unit,"source":call.source}]);
            report["unitsSha256"] = json!(sha256(report["units"].to_string().as_bytes()));
            report["diagnostics"] = Value::Array(diagnostics);
            report["verified"] = proof["verified"].clone();
            report["document"] = proof;
            return Ok(report);
        };
        require(receipt["mode"] == "project")?;
        let worker = self.worker()?;
        packages::with_manuscript(root, |linked, views, book, executable| {
            let changed = || Error::new(0, "package.changed: assessment snapshot");
            for key in [
                "manifestSha256",
                "lockSha256",
                "environmentSha256",
                "revisions",
                "inputs",
            ] {
                if linked[key].is_null() || linked[key] != receipt[key] {
                    return Err(changed());
                }
            }
            let mut active = linked["settings"].clone();
            active["budgetOverride"] = receipt["settings"]["budgetOverride"].clone();
            active["budget"] = json!(work);
            if active != receipt["settings"] || linked["complete"] != true {
                return Err(changed());
            }
            let units = match super::format::units(&linked["modules"], views) {
                Ok(units) => units,
                Err(_) => return Ok(Err(missing())),
            };
            Ok(linked_assessment(call, units, book, executable, worker))
        })?
    }
}

/// Both disk and unsaved sources go through one live per-declaration
/// assessment. The caller is responsible for holding the original capture.
pub(super) fn linked_assessment(
    call: &Call,
    units: Vec<Unit>,
    book: Option<&[u8]>,
    executable: &Path,
    worker: &mut crate::worker::Worker,
) -> Result<Value> {
    let work = budget(&call.receipt)?;
    require(call.receipt["mode"] == "project")?;
    let mut report = record(call, work);
    if units
        .iter()
        .any(|u| call.receipt["revisions"][&u.path] != u.link["revision"])
    {
        return Err(Fault::new(
            "package.changed",
            "Inconsistent project source revision",
        ));
    }
    if !worker.live(executable) {
        return Err(Error::new(0, "package.environment: inactive assessment worker").into());
    }
    paper::check_project(&call.receipt, &units, book)?;
    let reports = claims::assess(Some(worker), &units, &[], work)?;
    if !worker.live(executable) {
        return Err(Error::new(0, "package.environment: revoked assessment worker").into());
    }
    let issues = project_issues(&units, &reports)?;
    report["verified"] =
        json!(!reports.is_empty() && reports.values().all(|r| r["verified"] == true));
    report["diagnostics"] = Value::Array(issues);
    report["claims"] = Value::Object(reports.into_iter().collect());
    report["units"] = Value::Array(
        units
            .into_iter()
            .map(|u| {
                let mut row = json!({"path":u.path,"name":u.name,"source":u.source});
                row["link"] = u.link;
                row["resolution"] = u.resolution;
                row
            })
            .collect(),
    );
    // Diamond dependencies have one linked module for several paths.
    // Pin the ordered linked inputs as well as every captured revision.
    report["unitsSha256"] = json!(sha256(report["units"].to_string().as_bytes()));
    Ok(report)
}

pub(super) fn summary(report: &Value) -> Result<Value> {
    stages::review(report)
}
