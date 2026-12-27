//! Source projections and exit classifications are shared by all transports.
use super::{select, Call, Fault};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn suggestion(report: &Value, entry: &Value, source: &str, out: &mut Value) -> Option<()> {
    let name = entry["name"].as_str()?;
    let names = select::names(report);
    let (_, fact) = entry["premises"]
        .as_object()?
        .iter()
        .find(|(id, _)| names.get(id.as_str()) == Some(&name))?;
    let goal = select::render(&entry["goal"], &names, false)?;
    let actual = select::render(fact, &names, false)?;
    let [start, end] = select::span(&entry["source"])?;
    // A calculation node starts at the relation. Include the written left
    // endpoint, but keep indentation, trailing comments and line endings.
    let start = source.get(..start)?.rfind('\n').map_or(0, |n| n + 1);
    let body = source.get(start..end)?.split("--").next()?.trim_end();
    let text = body.trim_start();
    if text.contains(['\r', '\n'])
        || text.split_whitespace().last() != Some(name)
        || !text.contains(" by ")
    {
        return None;
    }
    let replacement = format!("{actual}  by {name}");
    let range = [start + body.len() - text.len(), start + body.len()];
    out["expected"] = json!(goal);
    out["actual"] = json!({"reference":name,"type":actual});
    out["message"] = json!(format!(
        "This step needs {goal}. The reason {name} proves {actual}."
    ));
    out["suggestion"] = json!({"replaceStepWith":replacement,"verified":false});
    out["suggestions"] = json!([{"revision":report["revision"],"span":range,"text":replacement,
        "class":"review","verified":false}]);
    Some(())
}

/// Explain typed findings with the same scoped names as inspection.
/// Only the original checker and audit records supply evidence.
pub(crate) fn describe(report: &Value, row: &mut Value) {
    let evidence = &row["evidence"];
    let path = select::items(&evidence["dependencyPath"])
        .iter()
        .filter_map(Value::as_str)
        .collect::<Vec<_>>();
    if !path.is_empty() {
        let message = row["message"].as_str().unwrap_or_default();
        row["message"] = json!(format!("{message} Dependency path {}", path.join(" → ")));
        return;
    }
    let kind = row["code"].as_str();
    if !matches!(kind, Some("proof.hole" | "proof.reason_type_mismatch")) {
        return;
    }
    let names = select::names(report);
    let render = |key: &str| select::render(&evidence[key], &names, false);
    if kind == Some("proof.reason_type_mismatch") {
        if row["actual"].is_null() {
            if let (Some(goal), Some(actual)) = (render("expected"), render("actual")) {
                row["message"] = json!(format!(
                    "This step needs {goal}. The cited evidence proves {actual}."
                ));
            }
        }
        return;
    }
    let Some(goal) = render("goal") else {
        return;
    };
    let mut context = Vec::new();
    for value in select::items(&evidence["context"]) {
        let Some(id) = value.as_str() else { return };
        let Some(name) = names.get(id) else { return };
        let ty = if let Some(prop) = evidence["premises"].get(id) {
            select::render(prop, &names, false)
        } else {
            select::node(report, value)
                .and_then(|n| n["type"].as_str())
                .map(str::to_owned)
        };
        context.push(ty.map_or_else(|| name.to_string(), |ty| format!("{name} : {ty}")));
    }
    let goal = if context.is_empty() {
        format!("Prove {goal}.")
    } else {
        format!("Prove {goal} in the context {}.", context.join(", "))
    };
    row["message"] = json!(goal);
}

pub(crate) fn locate(report: &mut Value, source: &str) {
    let mut issues = report["diagnostics"].take();
    let graph = if report["resolution"].is_object() {
        &report["resolution"]
    } else {
        &*report
    };
    let syntax: BTreeMap<_, _> = select::items(&graph["mir"]["syntax"])
        .iter()
        .filter_map(|row| Some((row["id"].as_str()?, &row["span"])))
        .collect();
    for issue in issues.as_array_mut().into_iter().flatten() {
        if !issue.is_object() {
            continue;
        }
        if issue["span"].is_null() {
            if let Some(span) = issue["origin"].as_str().and_then(|s| syntax.get(s)) {
                issue["span"] = (*span).clone();
            }
        }
        let Some([start, end]) = select::span(&issue["span"]) else {
            continue;
        };
        let mut last = &Value::Null;
        let mut count = 0;
        let mut owner = &Value::Null;
        for entry in select::items(&report["completion"]["entries"]) {
            if entry["declaration"] != *owner {
                owner = &entry["declaration"];
                count = 0;
            }
            if entry["step"] != *last {
                count += 1;
                last = &entry["step"];
            }
            let Some([a, b]) = select::span(&entry["source"]) else {
                continue;
            };
            if a > start || end > b {
                continue;
            }
            issue["step"] = json!(format!("s{count}"));
            issue["declaration"] = owner.clone();
            issue["revision"] = report["revision"].clone();
            if let Some(prefix) = source.get(..start) {
                let line = prefix.matches('\n').count() + 1;
                let column = prefix
                    .rsplit('\n')
                    .next()
                    .unwrap_or_default()
                    .chars()
                    .count()
                    + 1;
                let row = source
                    .lines()
                    .nth(line - 1)
                    .unwrap_or_default()
                    .split("--")
                    .next()
                    .unwrap_or_default()
                    .trim();
                issue["source"] = json!({"line":line,"text":row,"reasonColumn":column});
            }
            if issue["code"] == "proof.reason_type_mismatch" {
                suggestion(report, entry, source, issue);
            }
            break;
        }
    }
    report["diagnostics"] = issues;
}

// Keep the original typed completion and audit records. Legacy display fields
// are projections, and never participate in a verification decision.
pub(super) fn verified_view(report: &mut Value, source: &str) {
    locate(report, source);
    let mut decls = report["completion"]["declarations"].clone();
    for decl in decls.as_array_mut().into_iter().flatten() {
        let mut steps = Vec::new();
        for entry in select::items(&report["completion"]["entries"]) {
            if entry["declaration"] != decl["name"] {
                continue;
            }
            let mut row = json!({"stepId":entry["step"],"goal":entry["goal"],"completion":entry});
            if select::node(report, &entry["reason"]).is_some_and(|n| n["form"] == "method") {
                row["method"] = entry["name"].clone();
            }
            steps.push(row);
        }
        decl["steps"] = Value::Array(steps);
    }
    report["declarations"] = decls;
    report["obligations"] = json!(select::holes(report));
    let mut lean =
        json!({"status":if report["state"]=="unavailable"{"unavailable"}else{"not_run"}});
    if let Some(result) = report["first"]["result"].as_object() {
        for (key, value) in result {
            if key != "closure" {
                lean[key] = value.clone();
            }
        }
    }
    if report["leanQueries"].is_object() {
        lean["search"] = report["leanQueries"]["search"].clone();
        lean["expansions"] = report["leanQueries"]["expansions"].clone();
    }
    report["lean"] = lean;
    if report.get("statementPreserved").is_none() {
        report["statementPreserved"] = report["audit"]["comparison"]["corresponds"].clone();
    }
    if report.get("axiomDelta").is_none() {
        report["axiomDelta"] = Value::Null;
    }
}

fn diagnostic(call: &Call, row: &Value, trial: &Value) -> Value {
    let code = row["code"].as_str().unwrap_or("proof.rejected");
    let category = code.split('.').next().unwrap_or("input");
    let span = select::span(&row["span"])
        .or_else(|| {
            let offset = usize::try_from(row["offset"].as_u64()?).ok()?;
            Some([offset, offset])
        })
        .filter(|[a, b]| {
            trial["source"]
                .as_str()
                .unwrap_or(&call.source)
                .get(*a..*b)
                .is_some()
        });
    let file = (!call.unit.is_empty()).then_some(&call.unit);
    let mut result = json!({"code":code,"category":category,
        "message":row["message"].as_str().unwrap_or(code),
        "severity":row["severity"].as_str().unwrap_or("error"),
        "file":file,"span":span,"related":select::items(&row["related"]),
        "suggestions":select::items(&row["suggestions"])});
    if matches!(
        call.command.as_str(),
        "lint"
            | "test"
            | "ci"
            | "check"
            | "audit"
            | "doc"
            | "prove"
            | "simplify"
            | "export"
            | "import"
    ) || matches!(call.command.as_str(), "verify" | "roundtrip")
        && call.receipt["mode"] == "project"
    {
        if let Some(file) = row["file"].as_str() {
            result["file"] = json!(file);
            result["span"] = json!(select::span(&row["span"]));
            if let Some(revision) = call.receipt["revisions"].get(file) {
                result["revision"] = revision.clone();
            }
        } else if code.starts_with("module.") {
            // Link failures carry a project-relative path but no byte range.
            // Attribute only an unambiguous member of this exact snapshot.
            let detail = row["message"]
                .as_str()
                .and_then(|s| s.split_once(": "))
                .map(|(_, s)| s);
            let mut paths = call.receipt["revisions"]
                .as_object()
                .into_iter()
                .flat_map(|entries| entries.keys())
                .filter(|key| {
                    detail
                        .and_then(|s| s.strip_prefix(key.as_str()))
                        .is_some_and(|s| s.starts_with(' '))
                });
            result["file"] = match (paths.next(), paths.next()) {
                (Some(file), None) => json!(file),
                _ => Value::Null,
            };
        }
        for key in ["category", "evidence", "path"] {
            if let Some(value) = row.get(key) {
                result[key] = value.clone();
            }
        }
        result["fixClass"] = json!(super::lint::fix_class(&result["suggestions"]));
    }
    if let Some(revision) = trial["after"]["revision"].as_str() {
        result["revision"] = json!(revision);
    }
    for key in ["step", "declaration", "expected", "actual", "origin"] {
        if let Some(value) = row.get(key) {
            result[key] = value.clone();
        }
    }
    result
}

fn classify(command: &str, result: &Value) -> u8 {
    if result["state"] == "unavailable" || result["status"] == "unavailable" {
        return 3;
    }
    match command {
        "init" | "build" => {
            if result["complete"] == true
                && result["verified"] == false
                && result["proofState"] == "unchecked"
            {
                0
            } else {
                3
            }
        }
        "doctor" => {
            if result["state"] == "ready" && result["verified"] == false {
                0
            } else {
                3
            }
        }
        "doc" => {
            if result["format"] == "lath.paper"
                && result["version"] == 1
                && matches!(
                    result["state"].as_str(),
                    Some("verified" | "incomplete" | "conditional" | "rejected")
                )
                && result["verified"] == (result["state"] == "verified")
                && result["claims"].is_object()
                && result["tex"].as_str().is_some_and(|s| {
                    !s.is_empty() && result["texSha256"] == super::sha256(s.as_bytes())
                })
                && result["exitCode"] == 0
                && result["diagnostics"] == json!([])
            {
                0
            } else {
                3
            }
        }
        "apply" if result["applied"] == true => {
            if result["newRevision"].is_string()
                && result["newRevision"] == result["after"]["revision"]
                && result["newSnapshot"].is_string()
                && (result["verified"] == true || result["stepAudit"]["verified"] == true)
            {
                0
            } else {
                3
            }
        }
        "apply" => 1,
        "verify" | "compare" | "try" | "roundtrip" => {
            if !result["verified"].is_boolean() {
                return 3;
            }
            if result["verified"] == true
                || (command == "try" && result["stepAudit"]["verified"] == true)
            {
                0
            } else {
                1
            }
        }
        "format" => match result["exitCode"].as_u64() {
            Some(0)
                if result["verified"] == false
                    && result["state"] == "formatted"
                    && result["text"].is_string()
                    && result["diagnostics"] == json!([])
                    && result["evidence"]["idempotent"] == true =>
            {
                0
            }
            Some(1) if !select::items(&result["diagnostics"]).is_empty() => 1,
            _ => 3,
        },
        "lint" => match result["exitCode"].as_u64() {
            Some(0)
                if !select::items(&result["diagnostics"])
                    .iter()
                    .any(|row| row["severity"] == "error") =>
            {
                0
            }
            Some(1) if !select::items(&result["diagnostics"]).is_empty() => 1,
            _ => 3,
        },
        "to-lean" | "from-lean" if !result["text"].is_string() => 1,
        _ => 0,
    }
}

pub(super) fn envelope(call: &Call, response: Result<Value, Fault>) -> Value {
    let (exit, result, err) = match response {
        Ok(result) if call.command == "ci" => {
            (super::ci::classify(call, &result), result, Value::Null)
        }
        Ok(result)
            if matches!(
                call.command.as_str(),
                "prove" | "simplify" | "import" | "export"
            ) || call.command == "roundtrip" && result.get("bundle").is_some() =>
        {
            (super::actions::classify(call, &result), result, Value::Null)
        }
        Ok(result)
            if matches!(call.command.as_str(), "check" | "audit")
                || (call.command == "verify" && result.get("assessment").is_some()) =>
        {
            (
                super::ci::classify_assessment(call, &result),
                result,
                Value::Null,
            )
        }
        Ok(result) if call.command == "test" => {
            (super::testing::classify(call, &result), result, Value::Null)
        }
        Ok(result) => (classify(&call.command, &result), result, Value::Null),
        Err(f) => {
            let mut err = json!({"code":f.code,"message":f.message});
            if let Some([a, b]) = f.span {
                err["span"] = json!([a, b]);
                if let Some(prefix) = call.source.get(..a) {
                    let line = prefix.matches('\n').count() + 1;
                    err["source"] = json!({"line":line,"text":call.source.split('\n').nth(line-1).unwrap_or_default()});
                    err["expected"] = json!("a complete Lath document");
                }
            }
            (f.exit, Value::Null, err)
        }
    };
    let mut issues = Vec::new();
    if !err.is_null() {
        issues.push(diagnostic(call, &err, &Value::Null));
    } else {
        let trial = if matches!(
            call.command.as_str(),
            "try" | "apply" | "prove" | "simplify"
        ) {
            &result
        } else {
            &Value::Null
        };
        for item in select::items(&result["diagnostics"]) {
            issues.push(diagnostic(call, item, trial));
            for sub in select::items(&item["diagnostics"]) {
                issues.push(diagnostic(call, sub, trial));
            }
        }
        if exit == 3 && issues.is_empty() {
            issues.push(diagnostic(
                call,
                &json!({"code":"evidence.missing","message":"Proof evidence is unavailable"}),
                trial,
            ));
        }
    }
    issues.sort_by(|a, b| {
        a["file"]
            .as_str()
            .cmp(&b["file"].as_str())
            .then_with(|| select::span(&a["span"]).cmp(&select::span(&b["span"])))
            .then_with(|| a["code"].as_str().cmp(&b["code"].as_str()))
    });
    let reason = call.receipt["snapshot"].is_null().then(|| {
        err["message"]
            .as_str()
            .unwrap_or("No manuscript for this operation")
    });
    let mut envelope = json!({"version":2,"id":call.id,"command":call.command,"exitCode":exit,
        "snapshot":call.receipt["snapshot"],"revisions":call.receipt["revisions"],
        "identityReason":reason,"diagnostics":issues,"error":err});
    envelope["result"] = result;
    envelope
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exit_classes() {
        assert_eq!(
            classify("search", &json!({"verified":false,"candidates":[]})),
            0
        );
        assert_eq!(
            classify("verify", &json!({"verified":false,"state":"incomplete"})),
            1
        );
        assert_eq!(classify("verify", &json!({"state":"unavailable"})), 3);
        assert_eq!(classify("verify", &json!({})), 3);
        let mut converted =
            json!({"verified":true,"converted":true,"status":"converted","class":"natural"});
        assert!(super::super::conversion_report(converted.clone()).is_err());
        converted["verified"] = json!(false);
        converted["status"] = json!("retained");
        assert_eq!(classify("roundtrip", &converted), 1);
        assert!(super::super::conversion_report(converted).is_err());
        let call = Call::default();
        assert_eq!(
            envelope(&call, Err(Fault::params("missing")))["exitCode"],
            2
        );
        let draft = json!({"verified":false,"stepAudit":{"verified":true}});
        assert_eq!(classify("try", &draft), 0);
        assert_eq!(classify("verify", &draft), 1);
        let valid = include_str!("../../../../examples/strict_bound.lath")
            .replace("by hab", "by hab -- λ")
            .replace('\n', "\r\n");
        let mut damaged = valid.replace("a ≤ b  by", "a < b  by");
        let mut report = crate::completion::inspect(&damaged, "Main.lath", 512);
        locate(&mut report, &damaged);
        let edit = &report["diagnostics"][0]["suggestions"][0];
        let [a, b] = select::span(&edit["span"]).unwrap();
        damaged.replace_range(a..b, edit["text"].as_str().unwrap());
        assert_eq!(damaged, valid);
    }
}
