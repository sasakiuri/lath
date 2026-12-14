//! Attach source evidence without changing checker codes, ranges or severity.
use super::*;

fn dependency_path<'a>(doc: &Document<'a>, start: &'a Value, dependency: &str) -> Vec<&'a str> {
    let mut path = vec![text(&start["name"])];
    let mut current = dependency;
    let table = items(&doc.report["resolution"]["declarations"]);
    while let Some(row) = table.iter().find(|r| r["name"] == current) {
        if path.contains(&current) {
            break;
        }
        path.push(text(&row["name"]));
        let Some(node) = doc.nodes.get(text(&row["id"])) else {
            break;
        };
        let range = doc.range(node);
        let Some(next) = items(&doc.report["resolution"]["diagnostics"])
            .iter()
            .find(|e| {
                e["code"] == "proof.incomplete_dependency"
                    && span(&e["span"]).is_some_and(|s| contains(range, s))
            })
            .and_then(|e| e["dependency"].as_str())
        else {
            break;
        };
        current = next;
    }
    path
}

pub(super) fn explain(doc: &Document<'_>, row: &mut Value) {
    let code = text(&row["code"]).to_owned();
    let message = match code.as_str() {
        "scope.duplicate" => "This declaration repeats an existing name. Choose a distinct name.",
        "scope.capture" => "This binder hides an active name. Choose a fresh name.",
        "proof.hole" => "This goal still needs a proof.",
        "proof.incomplete_dependency" => "The cited declaration has an unfinished proof.",
        "proof.reason_type_mismatch" => "The cited evidence does not establish this goal.",
        "axiom.unapproved" => "The declaration requires an unapproved axiom.",
        _ => &code,
    };
    row["severity"] = json!("error");
    row["category"] = json!(code.split('.').next().unwrap_or("proof"));
    row["file"] = json!(doc.unit);
    row["revision"] = doc.report["revision"].clone();
    if row["message"].is_null() {
        row["message"] = json!(message);
    }
    if row["suggestions"].is_null() {
        row["suggestions"] = json!([]);
    }
    if row["related"].is_null() {
        row["related"] = json!([]);
    }
    let Some(bounds) = span(&row["span"]) else {
        return;
    };
    let Some(owner) = doc.owner(bounds) else {
        return;
    };
    row["declaration"] = owner["name"].clone();
    row["declarationId"] = owner["id"].clone();
    let mut evidence = json!({});
    let mut locations = Vec::new();
    if matches!(code.as_str(), "scope.duplicate" | "scope.capture") {
        let name = if code == "scope.duplicate" {
            text(&owner["name"])
        } else {
            doc.extract(bounds)
        };
        let prior = items(&doc.report["resolution"]["mir"]["nodes"])
            .iter()
            .filter(|n| n["name"] == name && matches!(text(&n["kind"]), "declaration" | "binder"))
            .map(|n| (n, doc.range(n)))
            .filter(|(n, s)| {
                s[0] < bounds[0] && (n["kind"] == "declaration" || contains(doc.range(owner), *s))
            })
            .max_by_key(|(_, s)| s[0]);
        if let Some((n, range)) = prior {
            locations.push(related(doc.unit, range, "Earlier declaration or binding"));
            evidence["conflict"] = n["id"].clone();
        }
    }
    if let Some(dependency) = row["dependency"].as_str() {
        let path = dependency_path(doc, owner, dependency);
        for name in path.iter().skip(1) {
            if let Some((_, prior)) = doc.owners.values().find(|(_, d)| d["name"] == *name) {
                locations.push(related(doc.unit, doc.range(prior), "Required declaration"));
            }
        }
        evidence["dependencyPath"] = json!(path);
    } else if code == "axiom.unapproved" {
        evidence["dependencyPath"] = json!([owner["name"]]);
    }
    if let Some(entry) = doc
        .entries()
        .iter()
        .find(|e| span(&e["source"]).is_some_and(|s| contains(s, bounds)))
    {
        for key in ["goal", "context", "premises", "step", "reason"] {
            evidence[key] = entry[key].clone();
        }
        if code == "proof.reason_type_mismatch" {
            evidence["expected"] = entry["goal"].clone();
            for id in doc.targets(text(&entry["reason"]), "uses") {
                if let [key] = doc.targets(id, "refers") {
                    if let Some(actual) = entry["premises"].get(*key) {
                        evidence["actual"] = actual.clone();
                        evidence["reference"] = json!(key);
                        locations.push(related(
                            doc.unit,
                            doc.range(doc.nodes[key]),
                            "Type of the cited premise",
                        ));
                        break;
                    }
                }
            }
        }
    }
    if !locations.is_empty() {
        row["related"] = Value::Array(locations);
    }
    row["evidence"] = evidence;
}
