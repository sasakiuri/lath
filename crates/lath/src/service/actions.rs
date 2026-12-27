//! Checked, read-only actions. Neither a candidate nor the existence of a
//! rendering is sufficient to publish a successful proof or conversion.
mod exchange;
pub(super) mod prove;
mod simplify;
#[cfg(test)]
mod tests;

use super::{select::items, sha256, Call, Fault, Params, Session};
use serde_json::{json, Value};
use std::path::Path;

fn missing() -> Fault {
    Fault::unavailable(
        "evidence.missing",
        "Incomplete or inconsistent action evidence",
    )
}

fn revision(call: &Call) -> Option<&str> {
    if call.unit.is_empty() {
        return (call.command == "roundtrip" && call.receipt["mode"] == "project")
            .then(|| call.receipt["snapshot"].as_str())?;
    }
    call.receipt["revisions"][&call.unit]
        .as_str()
        .filter(|revision| *revision == sha256(call.source.as_bytes()))
}

pub(super) fn classify(call: &Call, result: &Value) -> u8 {
    let Some(expected) = revision(call) else {
        return 3;
    };
    if result["revision"] != expected || !result["diagnostics"].is_array() {
        return 3;
    }
    if call.command == "simplify" {
        return simplify::classify(call, result);
    }
    let issues = items(&result["diagnostics"]);
    if result["verified"] == false
        && result["exitCode"] == 1
        && matches!(result["state"].as_str(), Some("rejected" | "incomplete"))
        && issues
            .iter()
            .any(|row| row["code"].is_string() && row["severity"] != "warning")
        && (call.command == "prove" || (result["converted"] == false && result["text"].is_null()))
    {
        return 1;
    }
    if result["verified"] != true
        || result["state"] != "verified"
        || result["exitCode"] != 0
        || issues
            .iter()
            .any(|row| !matches!(row["severity"].as_str(), Some("warning" | "information")))
    {
        return 3;
    }
    let checked = match call.command.as_str() {
        "prove" => prove::checked(call, result),
        "import" | "export" => exchange::checked(call, result),
        "roundtrip" => exchange::checked_project(call, result),
        _ => false,
    };
    if checked {
        0
    } else {
        3
    }
}

impl Session {
    pub(super) fn action(
        &mut self,
        call: &Call,
        p: &Params,
        root: Option<&Path>,
    ) -> Result<Value, Fault> {
        let budget = call.receipt["settings"]["budget"]
            .as_u64()
            .and_then(|n| u16::try_from(n).ok())
            .filter(|b| *b <= 4096)
            .ok_or_else(missing)?;
        let mut report = match call.command.as_str() {
            "import" if call.unit.ends_with(".lath") => {
                return Err(Fault::params("Expected a Lean manuscript"))
            }
            "import" => exchange::convert(self.worker()?, call, budget, p.explicit)?,
            _ if call.unit.ends_with(".lean") || p.lean == Some(true) => {
                return Err(Fault::params("Expected a Lath manuscript"));
            }
            "prove" => prove::run(self, call, p, budget)?,
            "simplify" => simplify::run(self, call, p, budget)?,
            "export" => exchange::convert(self.worker()?, call, budget, false)?,
            "roundtrip" if p.budget.is_some() => {
                return Err(Fault::params(
                    "A project round trip uses the locked project budget",
                ))
            }
            "roundtrip" => exchange::project(self.worker()?, call, root.ok_or_else(missing)?)?,
            _ => return Err(Fault::params("Unknown manuscript action")),
        };
        report["exitCode"] = match report["state"].as_str() {
            Some("verified") => json!(0),
            Some("incomplete" | "rejected") => json!(1),
            _ => {
                return Err(Fault::unavailable(
                    report["diagnostics"][0]["code"]
                        .as_str()
                        .unwrap_or("evidence.missing"),
                    report["diagnostics"][0]["message"]
                        .as_str()
                        .unwrap_or("Action evidence is unavailable"),
                ))
            }
        };
        // Do not release a verified label or printable text alongside a
        // contradictory infrastructure exit, even on a later transport fault.
        if classify(call, &report) == 3 {
            return Err(missing());
        }
        Ok(report)
    }
}
