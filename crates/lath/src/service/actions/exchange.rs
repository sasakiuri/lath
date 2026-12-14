//! Only the closed importer and the checked reading service can supply these
//! reports. Return the exact bytes which survived the reverse import.
use super::{items, missing, revision, sha256, Call, Fault};
use crate::{
    closure,
    conversion::{self, natural},
    evidence, lean_import, packages, project_conversion,
    service::{conversion_report, repair},
    worker::Worker,
    Error,
};
use serde_json::{json, Value};
use std::path::Path;

pub(super) fn convert(
    worker: &mut Worker,
    call: &Call,
    budget: u16,
    explicit: bool,
) -> Result<Value, Fault> {
    let (source, unit) = (&call.source, &call.unit);
    let mut report = conversion_report(match call.command.as_str() {
        "import" if explicit => natural::from_lean_explicit(worker, source, unit),
        "import" => natural::from_lean(worker, source, unit, budget),
        _ => natural::from_lath(worker, source, unit, budget),
    })?;
    let state = match report["status"].as_str() {
        Some("converted") => "verified",
        Some("incomplete") => "incomplete",
        Some("unsupported" | "retained" | "mismatch" | "rejected") => "rejected",
        _ => "unavailable",
    };
    report["state"] = json!(state);
    report["text"] = if state != "verified" {
        Value::Null
    } else if call.command == "import" {
        report["reconstructed"].clone()
    } else {
        report["import"]["source"].clone()
    };
    Ok(report)
}

fn imported(report: &Value) -> &Value {
    if report["language"] == "lean" {
        &report["original"]
    } else {
        &report["import"]
    }
}

// Enforce the archive binding, the complete low-level inventory and both
// kernel-checked endpoints. All conversions, including project projections,
// compare the checked Core, auxiliary declarations and dependency closure.
fn preserved(report: &Value, unit: &str, source: &str, lean: bool) -> bool {
    let Some(recovered) = report["reconstructed"].as_str() else {
        return false;
    };
    let input = imported(report);
    let Some(code) = input["source"].as_str() else {
        return false;
    };
    let record = &input["evidence"];
    let request = &record["request"];
    let params = &request["params"];
    let core = &record["result"];
    let low = &report["lowLevel"];
    let fidelity = &report["fidelity"];
    let natural = report["class"] == "natural";
    if report["status"] != "converted"
        || report["converted"] != true
        || report["verified"] != true
        || report["unit"] != unit
        || report["language"] != if lean { "lean" } else { "lath" }
        || conversion::recover(report).ok().as_deref() != Some(source)
        || !natural && report["class"] != "structured"
        || report["dependsOnRetainedSource"] != false
        || fidelity["proofStructure"] != "checked"
        || fidelity["naturalWording"] != natural
        || fidelity["bytes"] != "archived"
        || fidelity["comments"] != "archived"
        || input["unit"] != unit
        || input["revision"] != sha256(code.as_bytes())
        || input["submitted"] != true
        || input["status"] != "imported"
        || input["environment"] != lean_import::environment()
        || !lean_import::matches_submission(code, input)
        || request["method"] != "verify"
        || request["version"] != 2
        || params["closure"] != 1
        || core["status"] != "accepted"
        || evidence::validate_result(core, params).is_err()
        || low["revision"] != input["revision"]
        || low["unit"] != unit
        || items(&low["declarations"]).len() != items(&core["declarations"]).len()
        || low["auxiliaryEvidence"] != core["auxiliaryEvidence"]
        || !closure::inventories(core).is_ok_and(|rows| rows == low["inventories"])
        || !report["reading"]["decisions"].is_array()
        || items(&report["reading"]["declarations"]).len() != items(&core["declarations"]).len()
        || repair::audited(&report["replay"], unit, recovered).is_err()
        || conversion::equivalent(core, &report["replay"]["first"]["result"]).is_err()
    {
        return false;
    }
    if lean {
        report["lath"] == recovered && code == source
    } else {
        let original = &report["original"];
        let spelling = report
            .get("presentation")
            .map_or(&report["lean"], |p| &p["code"]);
        report["lean"] == original["emission"]["code"]
            && spelling == code
            && repair::audited(original, unit, source).is_ok()
            && conversion::equivalent(&original["first"]["result"], core).is_ok()
    }
}

pub(super) fn checked(call: &Call, report: &Value) -> bool {
    let lean = call.command == "import";
    let output = if lean {
        &report["reconstructed"]
    } else {
        &report["import"]["source"]
    };
    report["text"].is_string()
        && &report["text"] == output
        && preserved(report, &call.unit, &call.source, lean)
}

pub(super) fn checked_project(call: &Call, report: &Value) -> bool {
    let bundle = &report["bundle"];
    let Some(lean) = bundle["lean"].as_str() else {
        return false;
    };
    let Some(projection) = report["projection"].as_str() else {
        return false;
    };
    let Some(files) = report["files"].as_object() else {
        return false;
    };
    let modules = items(&bundle["modules"]);
    let conversion = &report["conversion"];
    let restored = &report["restored"];
    if call.receipt["mode"] != "project"
        || report["scope"] != "project"
        || report["converted"] != true
        || report["status"] != "converted"
        || bundle["format"] != "lath.project"
        || bundle["version"] != 1
        || !bundle["snapshot"].is_string()
        || bundle["snapshot"] != report["linkedSnapshot"]
        || bundle["lockSha256"] != call.receipt["lockSha256"]
        || modules.is_empty()
        || files.len() != modules.len()
        || items(&report["modules"]).len() != modules.len()
        || items(&report["inventory"]).is_empty()
        || !preserved(conversion, "Projection", projection, false)
        || !preserved(restored, "Projection", lean, true)
        || conversion["import"]["source"] != lean
        || conversion::equivalent(
            &imported(conversion)["evidence"]["result"],
            &imported(restored)["evidence"]["result"],
        )
        .is_err()
    {
        return false;
    }
    let mut inventory = items(&report["inventory"]).iter();
    for (initial, rebuilt) in modules.iter().zip(items(&report["modules"])) {
        let Some(path) = initial["path"].as_str() else {
            return false;
        };
        let Some(text) = files.get(path).and_then(Value::as_str) else {
            return false;
        };
        if initial["revision"] != call.receipt["revisions"][path]
            || !initial["revision"].is_string()
            || rebuilt["path"] != path
            || rebuilt["revision"] != sha256(text.as_bytes())
            || initial["name"] != rebuilt["name"]
            || !initial["paper"].is_array()
        {
            return false;
        }
        for declaration in items(&initial["declarations"]) {
            let Some(row) = inventory.next() else {
                return false;
            };
            if ["id", "alias", "dependencies", "closure"]
                .iter()
                .any(|&k| row[k].is_null() || row[k] != declaration[k])
                || !row["instances"].is_object()
                || !row["axioms"].is_array()
            {
                return false;
            }
        }
    }
    inventory.next().is_none()
        && (call.unit.is_empty() || report["text"] == report["files"][&call.unit])
}

// A linked snapshot includes export tables and ordered module artifacts.
// Its digest is different from the input receipt used by the transports.
// Hold both captures, compare their shared fields and bind the returned
// bundle to that exact linked snapshot, including on project file requests.
pub(super) fn project(worker: &mut Worker, call: &Call, root: &Path) -> Result<Value, Fault> {
    let result = packages::with_manuscript(root, |held, _, _, executable| {
        if !worker.bound_to(executable) {
            return Err(Error::new(0, "package.environment: project worker revoked"));
        }
        for key in [
            "manifestSha256",
            "lockSha256",
            "settings",
            "settingsSha256",
            "environmentSha256",
            "inputs",
            "revisions",
        ] {
            if held[key].is_null() || held[key] != call.receipt[key] {
                return Err(Error::new(0, "package.changed: project inputs changed"));
            }
        }
        let mut report = project_conversion::roundtrip(root, worker)?;
        if report["bundle"]["snapshot"] != held["snapshot"] {
            return Err(Error::new(
                0,
                "package.changed: project conversion changed snapshots",
            ));
        }
        report["linkedSnapshot"] = held["snapshot"].clone();
        report["text"] = if call.unit.is_empty() {
            Value::Null
        } else {
            report["files"][&call.unit].clone()
        };
        report["state"] = json!("verified");
        report["diagnostics"] = json!([]);
        Ok(report)
    });
    let mut report = match result {
        Ok(report) => report,
        Err(e) => {
            let code = e
                .message
                .split_once(':')
                .map(|(k, _)| k)
                .unwrap_or("project_conversion.incomplete");
            if !code.starts_with("project_conversion.") {
                return Err(e.into());
            }
            if matches!(
                code,
                "project_conversion.unavailable"
                    | "project_conversion.incomplete"
                    | "project_conversion.stale"
            ) {
                return Err(Fault::unavailable(code, e.message.clone()));
            }
            json!({"status":"rejected","state":"rejected","verified":false,"converted":false,
                "bundle":null,"text":null,"diagnostics":[{"code":code,"message":e.message}]})
        }
    };
    report["scope"] = json!("project");
    report["revision"] = json!(revision(call).ok_or_else(missing)?);
    Ok(report)
}
