//! Work from grammar roles, resolved operation signatures and typed goals.
//! A word in a comment, quotation, name or unrelated category is inert.
use super::*;
use crate::mir;

pub(super) fn collect(doc: &Document<'_>, out: &mut Vec<Value>) {
    let begin = out.len();
    let graph = &doc.report["resolution"]["mir"];
    let mut operators = BTreeMap::new();
    for s in items(&graph["syntax"]) {
        let kind = text(&s["kind"]);
        let children = items(&s["children"]);
        let Some(id) = children.first().and_then(Value::as_str) else {
            continue;
        };
        if !matches!(
            kind,
            "strict" | "equality" | "successor" | "calculation" | "reason" | "factor" | "order"
        ) {
            continue;
        }
        let id = if matches!(kind, "strict" | "equality" | "successor") {
            text(&children[1])
        } else {
            id
        };
        let range = doc.at(id);
        let word = doc.extract(range);
        let preferred = match (kind, word) {
            ("strict", "lt") => "strict inequality",
            ("equality", "eq") => "equality",
            ("successor", "succ") => "successor",
            ("calculation", "calc") => "calculation",
            ("reason", "auto") => "automatic reasoning",
            ("order", "<=" | "≤") => "≤",
            ("factor", "×" | "·" | "*") => "*",
            _ => continue,
        };
        let notation = matches!(kind, "order" | "factor");
        if notation {
            operators.insert(range, (word, preferred));
        }
        if word == preferred {
            continue;
        }
        let code = if notation {
            "lint.notation"
        } else {
            "lint.shorthand"
        };
        let mut issue = doc.finding(
            code,
            range,
            &format!("Prefer {preferred} here."),
            json!({"spelling":word,"preferred":preferred,"origin":id}),
        );
        issue["suggestions"] = json!([doc.suggestion(range, preferred)]);
        doc.add(out, issue);
    }
    let mut groups: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for row in items(&graph["nodes"]) {
        if !matches!(text(&row["op"]), "≤" | "*") {
            continue;
        }
        let id = text(&row["id"]);
        let [signature] = doc.targets(id, "structure") else {
            continue;
        };
        let bounds = doc.range(row);
        let Some(owner) = doc.owner(bounds) else {
            continue;
        };
        let interval = if row["kind"] == "expression" {
            let [a, b] = items(&row["args"]) else {
                continue;
            };
            [
                doc.range(doc.nodes[text(a)])[1],
                doc.range(doc.nodes[text(b)])[0],
            ]
        } else if row["form"] == "comparison" {
            let [right] = doc.targets(id, "right") else {
                continue;
            };
            [bounds[0], doc.range(doc.nodes[right])[0]]
        } else {
            continue;
        };
        if interval[1] <= interval[0] {
            continue;
        }
        if let Some((&range, &(word, preferred))) =
            operators.range([interval[0], 0]..[interval[1], 0]).next()
        {
            if preferred == text(&row["op"]) && contains(interval, range) {
                groups
                    .entry((text(&owner["id"]), *signature))
                    .or_default()
                    .push((range, word, preferred));
            }
        }
    }
    for ((_, signature), mut occurrences) in groups {
        occurrences.sort();
        let (range, word, preferred) = occurrences[0];
        if occurrences.iter().all(|(_, w, _)| *w == word) {
            continue;
        }
        let mut issue = doc.finding(
            "lint.mixed_notation",
            range,
            &format!("Use {preferred} consistently for this operation."),
            json!({"signature":doc.nodes[signature]["signature"],"occurrences":occurrences}),
        );
        issue["related"] = Value::Array(
            occurrences
                .iter()
                .skip(1)
                .map(|(s, _, _)| related(doc.unit, *s, "Same operation"))
                .collect(),
        );
        issue["suggestions"] = Value::Array(
            occurrences
                .iter()
                .filter(|(_, w, _)| *w != preferred)
                .map(|(s, _, _)| doc.suggestion(*s, preferred))
                .collect(),
        );
        doc.add(out, issue);
    }
    if doc.checked {
        explicit_spelling(doc, out);
        spelling_check(doc, &mut out[begin..]);
        for (_, decl) in doc.owners.values() {
            duplicates(doc, decl, out);
        }
        steps(doc, out);
    }
}

// A local named premise is already mathematical evidence. Only a resolved
// legacy library application needs the explicit Lean introducer.
fn explicit_spelling(doc: &Document<'_>, out: &mut Vec<Value>) {
    for entry in doc.entries() {
        let Some(reason) = doc.nodes.get(text(&entry["reason"])) else {
            continue;
        };
        if reason["form"] != "application"
            || !items(&doc.report["resolution"]["libraryUses"])
                .iter()
                .any(|use_| use_["reason"] == entry["reason"])
        {
            continue;
        }
        let range = doc.range(reason);
        let raw = doc.extract(range);
        let proposal = format!("Lean {raw}");
        let mut row = doc.finding(
            "lint.shorthand",
            range,
            "Mark this library application explicitly to retain the exact evidence.",
            json!({"origin":reason["origin"],"spelling":raw,"preferred":proposal}),
        );
        row["suggestions"] = json!([doc.suggestion(range, &proposal)]);
        doc.add(out, row);
    }
}

// For surface aliases, require the very same already checked Lean program.
// Each replacement addresses one grammar node. Duplicate proposals from
// notation and mixed notation are coalesced before the compiler sees them.
fn spelling_check(doc: &Document<'_>, rows: &mut [Value]) {
    let mut changes = BTreeMap::new();
    for row in rows.iter() {
        for edit in items(&row["suggestions"]) {
            changes.insert(span(&edit["span"]).unwrap(), text(&edit["text"]).to_owned());
        }
    }
    if changes.is_empty() {
        return;
    }
    let mut trial = String::new();
    let mut end = 0;
    for ([a, b], replacement) in changes {
        if a < end {
            for row in rows {
                row["suggestions"] = json!([]);
            }
            return;
        }
        trial.push_str(&doc.source[end..a]);
        trial.push_str(&replacement);
        end = b;
    }
    trial.push_str(&doc.source[end..]);
    let compiled = completion::inspect(&trial, doc.unit, doc.budget());
    let matched = compiled["state"] == "pending"
        && compiled["emission"]["code"] == doc.report["emission"]["code"];
    let revision = sha256(trial.as_bytes());
    for row in rows {
        row["evidence"]["identicalEmission"] = json!(matched);
        row["evidence"]["previewRevision"] = json!(revision);
        if !matched {
            row["suggestions"] = json!([]);
        }
    }
}

fn duplicates(doc: &Document<'_>, decl: &Value, out: &mut Vec<Value>) {
    let mut prior: Vec<(&str, &Value)> = Vec::new();
    for id in doc.targets(text(&decl["id"]), "binds") {
        let node = doc.nodes[id];
        if node["role"] != "premise" {
            continue;
        }
        let Some(ty) = doc.entries().iter().find_map(|e| e["premises"].get(*id)) else {
            continue;
        };
        if let Some((first, _)) = prior.iter().find(|(_, t)| mir::alpha(t, ty)) {
            let mut issue=doc.finding("lint.duplicate_assumption",doc.range(node),
                "This assumption has the same scoped type as an earlier one. Review both before revising the statement.",
                json!({"binder":id,"first":first,"type":ty}));
            issue["related"] = json!([related(
                doc.unit,
                doc.range(doc.nodes[first]),
                "Earlier assumption of the same type"
            )]);
            doc.add(out, issue);
        } else {
            prior.push((*id, ty));
        }
    }
}

fn steps(doc: &Document<'_>, out: &mut Vec<Value>) {
    let mut longer = std::collections::HashSet::new();
    for n in doc
        .nodes
        .values()
        .filter(|n| n["kind"] == "step" && n["form"] == "chain")
    {
        let links = doc.targets(text(&n["id"]), "step");
        if links.len() > 1 {
            longer.extend(links.iter().copied());
        }
    }
    for entry in doc.entries() {
        let step = text(&entry["step"]);
        let g = &entry["goal"];
        if longer.contains(step) && matches!(text(&g[0]), "=" | "≤") && mir::alpha(&g[2], &g[3]) {
            let [start, _] = span(&entry["source"]).unwrap();
            let [_, end] = span(&entry["origin"]).unwrap();
            let mut issue=doc.finding("lint.redundant_step",[start,end],
                "This link repeats the same endpoint. Review the calculation before removing the step.",
                json!({"goal":g,"term":entry["term"]}));
            issue["step"] = entry["step"].clone();
            doc.add(out, issue);
        }
        if let Some(index) = entry["trace"].as_u64() {
            let reason = doc
                .nodes
                .get(text(&entry["reason"]))
                .copied()
                .unwrap_or(doc.nodes[step]);
            let trace = &doc.report["derivations"][index as usize];
            if matches!(text(&reason["form"]), "automatic" | "conclusion")
                && items(&trace["links"]).len() > 1
            {
                let mut issue=doc.finding("lint.automation",span(&entry["origin"]).unwrap(),
                    "This automatic step combines several inferences. Consider naming its intermediate premises.",
                    json!({"trace":index,"term":entry["term"],"inference":trace}));
                issue["step"] = entry["step"].clone();
                doc.add(out, issue);
            }
        }
    }
}
