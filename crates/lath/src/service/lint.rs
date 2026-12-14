//! Bind the writing review to the same locked inputs as other proof requests.
use super::{packages, select, Call, Fault, Params, Session};
use crate::{lint, settings};
use serde_json::{json, Value};
use std::path::Path;

impl Session {
    pub(super) fn lint_directory(
        &mut self,
        call: &mut Call,
        p: &Params,
        path: &Path,
    ) -> Result<Value, Fault> {
        let capture = || packages::project_input(path, self.root.as_deref(), p.budget);
        let (root, receipt) = capture()?;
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
        let snapshot = &call.receipt["snapshot"];
        let report = lint::project(self.worker()?, &root, None, &call.receipt);
        let (next, receipt) = packages::project_input(path, self.root.as_deref(), p.budget)?;
        if next != root || receipt != call.receipt {
            return Err(Fault::new(
                "edit.conflict",
                "The project changed during lint",
            ));
        }
        review(report?, snapshot)
    }

    pub(super) fn lint_file(
        &mut self,
        call: &Call,
        p: &Params,
        file: Option<&Path>,
    ) -> Result<Value, Fault> {
        if call.unit.ends_with(".lean") {
            return Err(Fault::params("Expected a Lath manuscript"));
        }
        let report = if call.receipt["mode"] == "project" {
            let root = match file {
                Some(path) => settings::resolve(path, self.root.as_deref(), p.budget)?.root,
                None => self
                    .root
                    .clone()
                    .ok_or_else(|| Fault::params("Missing project root"))?,
            };
            lint::project(self.worker()?, &root, Some(&call.unit), &call.receipt)?
        } else {
            lint::lint(self.worker()?, &call.source, &call.unit, &call.receipt)
        };
        review(report, &call.receipt["revisions"][&call.unit])
    }
}

// A review may fail on style even when the underlying proof is checked.
// Keep its proof evidence separate from the lint verdict.
pub(super) fn review(mut check: Value, revision: &Value) -> Result<Value, Fault> {
    if !matches!(check["exitCode"].as_u64(), Some(0 | 1 | 3))
        || !check["diagnostics"].is_array()
        || !check["lint"].is_object()
        || !revision.is_string()
    {
        return Err(Fault::unavailable(
            "evidence.missing",
            "Incomplete lint report",
        ));
    }
    let mut result = json!({"verified":false, "revision":revision,
        "state":check["state"], "exitCode":check["exitCode"], "diagnostics":check["diagnostics"]});
    // The backend can report unused variables in generated declarations
    // when a proof fails elsewhere. Preserve its entire transcript in
    // check, and surface every error against the original manuscript.
    for row in result["diagnostics"].as_array_mut().unwrap() {
        if let Some(messages) = row["diagnostics"].as_array_mut() {
            messages.retain(|d| {
                !matches!(
                    d["severity"].as_str(),
                    Some("warning" | "information" | "info")
                )
            });
        }
    }
    result["lint"] = check.as_object_mut().unwrap().remove("lint").unwrap();
    result["check"] = check;
    Ok(result)
}

pub(super) fn fix_class(suggestions: &Value) -> &'static str {
    ["semantic", "review", "safe"]
        .into_iter()
        .find(|class| {
            select::items(suggestions)
                .iter()
                .any(|s| s["class"] == *class)
        })
        .unwrap_or("none")
}

fn column(field: &Value) -> String {
    let mut text = String::new();
    for ch in field.as_str().unwrap_or("-").chars() {
        match ch {
            '\\' | '\t' | '\n' | '\r' => text.extend(ch.escape_default()),
            c if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}') => {
                text.extend(c.escape_unicode())
            }
            c => text.push(c),
        }
    }
    text
}

pub(super) fn print(reply: &Value) {
    let issues = select::items(&reply["diagnostics"]);
    for row in issues {
        let (a, b) = select::span(&row["span"])
            .map(|[a, b]| (a.to_string(), b.to_string()))
            .unwrap_or_else(|| ("-".into(), "-".into()));
        println!(
            "{}\t{}\t{}\t{a}\t{b}\t{}\t{}",
            column(&row["severity"]),
            column(&row["code"]),
            column(&row["fixClass"]),
            column(&row["file"]),
            column(&row["message"])
        );
    }
    println!(
        "summary\t{}\t{}\t{}",
        reply["exitCode"],
        issues.len(),
        column(&reply["snapshot"])
    );
}
