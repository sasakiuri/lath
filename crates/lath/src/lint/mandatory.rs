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
    if let Some(entry) = doc.entries().iter().find(|e| {
        if code == "proof.reason_type_mismatch" {
            doc.nodes
                .get(text(&e["reason"]))
                .is_some_and(|node| node["origin"] == row["origin"])
        } else {
            span(&e["source"]).is_some_and(|s| contains(s, bounds))
        }
    }) {
        for key in ["goal", "context", "premises", "step", "reason"] {
            evidence[key] = entry[key].clone();
        }
        if code == "proof.reason_type_mismatch" {
            let resolution = &doc.report["resolution"];
            let reason = text(&entry["reason"]);
            // The conclusion of an inference need not have the type of
            // any one operand. Use the checker on this exact obligation,
            // including its scoped premises and typed arguments.
            let obligation = items(&resolution["obligations"])
                .iter()
                .find(|item| item["reason"] == reason && item["step"] == entry["step"]);
            if let Some((expected, actual)) =
                obligation.and_then(|item| crate::mir::reason_types(&resolution["mir"], item))
            {
                evidence["expected"] = expected;
                evidence["actual"] = actual;
            }
            let mut references = Vec::new();
            for id in doc.targets(reason, "uses") {
                if let [key] = doc.targets(id, "refers") {
                    if entry["premises"].get(*key).is_some() {
                        references.push(*key);
                        locations.push(related(
                            doc.unit,
                            doc.range(doc.nodes[key]),
                            "Type of the cited premise",
                        ));
                    }
                }
            }
            if let [key] = references.as_slice() {
                if doc.nodes[reason]["form"] != "logic" {
                    evidence["reference"] = json!(key);
                }
            }
            evidence["references"] = json!(references);
        }
    }
    if !locations.is_empty() {
        row["related"] = Value::Array(locations);
    }
    row["evidence"] = evidence;
    crate::service::diagnostics::describe(doc.report, row);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mismatch(source: &str) -> Value {
        let mut report = completion::inspect(source, "Mismatch.lath", 512);
        crate::service::diagnostics::locate(&mut report, source);
        let mut issue = items(&report["diagnostics"])
            .iter()
            .find(|row| row["code"] == "proof.reason_type_mismatch")
            .unwrap_or_else(|| panic!("{}", report["diagnostics"]))
            .clone();
        let receipt = json!({});
        let doc = Document::new(source, &report, &receipt);
        explain(&doc, &mut issue);
        issue
    }

    #[test]
    fn implication_reports_the_result_of_the_application() {
        let row=mismatch("theorem mismatch\nlet P, Q, R : Prop\nassume f : P → Q\nassume p : P\nshow R\nproof\nby implication f p\nend");
        let evidence = &row["evidence"];
        let ids = items(&evidence["context"]);
        assert_eq!(evidence["expected"], json!(["reference", "Prop", ids[2]]));
        assert_eq!(evidence["actual"], json!(["reference", "Prop", ids[1]]));
        assert_eq!(evidence["references"], json!([ids[3], ids[4]]));
        assert_eq!(items(&row["related"]).len(), 2);
        assert!(evidence.get("reference").is_none());
        assert!(text(&row["message"]).contains("needs R"));
        assert!(text(&row["message"]).contains("proves Q"));
    }

    #[test]
    fn specialization_reports_the_instantiated_type() {
        let row=mismatch("theorem mismatch\nlet n : ℕ\nassume h : ∀ i : ℕ, i = i\nshow n < n\nproof\nby specialization h at n\nend");
        let evidence = &row["evidence"];
        let n = json!(["reference", "ℕ", evidence["context"][0]]);
        assert_eq!(evidence["expected"], json!(["<", "Prop", n, n]));
        assert_eq!(evidence["actual"], json!(["=", "Prop", n, n]));
    }

    #[test]
    fn direct_mismatch_retains_the_cited_premise() {
        let row =
            mismatch("theorem mismatch\nlet P, Q : Prop\nassume p : P\nshow Q\nproof\nby p\nend");
        let evidence = &row["evidence"];
        let ids = items(&evidence["context"]);
        assert_eq!(evidence["expected"], json!(["reference", "Prop", ids[1]]));
        assert_eq!(evidence["actual"], json!(["reference", "Prop", ids[0]]));
        assert_eq!(evidence["reference"], ids[2]);
        assert_eq!(items(&row["related"]).len(), 1);
    }

    #[test]
    fn descriptions_include_the_goal_context_and_dependency_path() {
        let source = include_str!("../../../../tests/lint/Errors.lath");
        let mut report = completion::inspect(source, "Errors.lath", 512);
        crate::service::diagnostics::locate(&mut report, source);
        let receipt = json!({});
        let doc = Document::new(source, &report, &receipt);
        let message = |code: &str| {
            let mut row = items(&report["diagnostics"])
                .iter()
                .find(|row| row["code"] == code)
                .unwrap()
                .clone();
            explain(&doc, &mut row);
            text(&row["message"]).to_owned()
        };
        let hole = message("proof.hole");
        assert!(hole.contains("n : ℕ") && hole.contains("n = n"), "{hole}");
        let path = message("proof.incomplete_dependency");
        assert!(path.contains("later → early"), "{path}");
        let wrong = message("proof.reason_type_mismatch");
        assert!(
            wrong.contains("x < y") && wrong.contains("x ≤ y"),
            "{wrong}"
        );
    }
}
