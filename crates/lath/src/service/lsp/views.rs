//! Presentation of the shared parser, scope checker and v2 proof service.
use super::{super::select, text::Document};
use crate::{completion, parser, settings::sha256, source::Kind};
use serde_json::{json, Value};
use std::collections::HashMap;

pub(super) const LEGEND: [&str; 9] = [
    "keyword",
    "variable",
    "number",
    "operator",
    "comment",
    "string",
    "type",
    "function",
    "parameter",
];

pub(super) fn tokens(doc: &Document) -> Option<Value> {
    let tree = parser::parse(&doc.source, "document").ok()?;
    // Only a leaf's accepted parent distinguishes e.g. the keyword
    // 'lemma' from a variable called 'lemma'. Keep recovery leaves visible.
    let mut parents = HashMap::new();
    for node in &tree.syntax {
        for (slot, &index) in node.children.iter().enumerate() {
            let child = &tree.syntax[index];
            if child.children.is_empty() {
                parents.insert(child.span, (node.kind, slot));
            }
        }
    }
    let mut data = vec![];
    let (mut last_line, mut last_column) = (0, 0);
    let (mut line, mut column) = (0usize, 0usize);
    for leaf in tree.tokens {
        let text = leaf.text;
        let length = text.encode_utf16().count();
        let parent = parents.get(&[leaf.token.start, leaf.token.end]).copied();
        let kind = match leaf.token.kind {
            Kind::Newline => {
                line += 1;
                column = 0;
                continue;
            }
            Kind::Space | Kind::Unknown => {
                if text == "\r" {
                    line += 1;
                    column = 0;
                } else {
                    column += length;
                }
                continue;
            }
            Kind::Symbol if crate::mir::scalar_domain(text) => 6,
            Kind::Symbol => 3,
            Kind::Name => match (text, parent) {
                ("Prop" | "Set", Some(("signature" | "codomain" | "value" | "body", _))) => 6,
                (_, Some(("statement", 0) | ("definition", 1))) => 7,
                (
                    _,
                    None
                    | Some(
                        ("reference" | "component" | "invalid", _)
                        | (
                            "binding" | "moreName" | "quantified" | "parameter" | "premise"
                            | "fact" | "action" | "dependency" | "link" | "display",
                            1,
                        )
                        | ("assignment", 0)
                        | ("body", 5)
                        | ("witness", 1 | 3)
                        | ("branches", 1 | 2 | 5 | 7)
                        | ("induction", 1 | 8 | 9),
                    ),
                ) => 1,
                _ => 0,
            },
            Kind::Number => 2,
            Kind::Comment => 4,
            Kind::Text => 5,
            Kind::Hole => 8,
        };
        let delta = line - last_line;
        let start = if delta == 0 {
            column - last_column
        } else {
            column
        };
        data.extend([delta, start, length, kind, 0]);
        last_line = line;
        last_column = column;
        column += length;
    }
    Some(json!({"resultId":format!("{}:{}",doc.version,doc.snapshot),"data":data}))
}

// Resolve the precise occurrence through the same scope graph as the
// compiler. A spelling can denote different premises in adjacent theorems.
fn assumption_view(
    doc: &Document,
    report: &Value,
    spans: &HashMap<&str, [usize; 2]>,
    byte: usize,
) -> Option<Value> {
    let mir = &report["mir"];
    let edges = select::items(&mir["edges"]);
    let (item, range) = select::items(&mir["nodes"]).iter().find_map(|item| {
        if !matches!(item["kind"].as_str(), Some("use" | "binder")) {
            return None;
        }
        let &[a, b] = spans.get(item["origin"].as_str()?)?;
        (a..b).contains(&byte).then_some((item, [a, b]))
    })?;
    let binder = if item["kind"] == "use" {
        let reference = edges
            .iter()
            .find(|e| e["from"] == item["id"] && e["role"] == "refers")?;
        select::node(report, &reference["to"])?
    } else {
        item
    };
    if binder["role"] != "assume" {
        return None;
    }
    let owner = edges
        .iter()
        .find(|e| e["to"] == binder["id"] && e["role"] == "binds")?;
    let argument = select::node(report, &owner["from"])?;
    if argument["kind"] != "argument" || argument["form"] != "assume" {
        return None;
    }
    let annotation = edges
        .iter()
        .find(|e| e["from"] == argument["id"] && e["role"] == "expression")?;
    let expression = select::node(report, &annotation["to"])?;
    let &[start, end] = spans.get(expression["origin"].as_str()?)?;
    let premise = doc.source.get(start..end)?;
    let name = binder["name"].as_str()?;
    let origin = *spans.get(binder["origin"].as_str()?)?;
    Some(json!({
        "contents":{"kind":"plaintext","value":format!("Assumption  {name} : {premise}")},
        "range":doc.range(range)?,
        "data":{"binder":binder["id"],"declarationRange":doc.range(origin)?,
            "statementRange":doc.range([start, end])?, "version":doc.version,
            "revision":doc.revision,"snapshot":doc.snapshot,"verified":false}
    }))
}

// The library compiler records written bounds, directions and calculations
// before Lean runs. Select the innermost view on this document's offsets.
fn library_view(doc: &Document, byte: usize) -> Option<Value> {
    if !doc.source.contains("namespace")
        || !(doc.source.contains('∈')
            || doc.source.contains('∑')
            || doc.source.contains('^')
            || doc.source.contains('↔')
            || doc.source.contains("assume")
            || doc.source.contains("induction")
            || doc.source.contains('[')
            || doc.source.contains("Fin")
            || doc.source.contains("membership")
            || doc.source.contains("calc"))
    {
        return None;
    }
    let report = crate::mir::library::compile(&doc.source).ok()?;
    let mir = &report["mir"];
    if mir["extensions"]["libraryProofs"] != 1 {
        return None;
    }
    let spans: HashMap<_, _> = select::items(&mir["syntax"])
        .iter()
        .filter_map(|n| Some((n["id"].as_str()?, select::span(&n["span"])?)))
        .collect();
    let selected = select::items(&mir["nodes"])
        .iter()
        .filter_map(|n| {
            let [a, b] = if let Some(view) = n.get("inclusion").or_else(|| n.get("equality")) {
                select::span(&view["span"])?
            } else if let Some(view) = n.get("equivalence") {
                *spans.get(view["operator"].as_str()?)?
            } else if let Some(view) = n.get("induction") {
                ["header", "baseLabel", "stepLabel"]
                    .iter()
                    .find_map(|key| {
                        let [start, end] = select::span(&view[*key])?;
                        (start..end).contains(&byte).then_some([start, end])
                    })?
            } else {
                if !matches!(
                    n["form"].as_str(),
                    Some("finiteType" | "finiteAccess" | "finiteSum" | "square")
                ) {
                    n.get("bounded")?;
                }
                *spans.get(n["origin"].as_str()?)?
            };
            (a..b).contains(&byte).then_some((n, [a, b]))
        })
        .min_by_key(|(_, [a, b])| b - a);
    let Some((node, range)) = selected else {
        return assumption_view(doc, &report, &spans, byte);
    };
    let extract = |origin: &Value| {
        let &[a, b] = spans.get(origin.as_str()?)?;
        doc.source.get(a..b)
    };
    if node["form"] == "square" {
        let base = extract(&node["base"])?;
        return Some(json!({
            "contents":{"kind":"plaintext","value":format!("Square of {base}")},
            "range":doc.range(range)?,
            "data":{"base":base,"exponent":node["exponent"],"version":doc.version,
                "revision":doc.revision,"snapshot":doc.snapshot,"verified":false}
        }));
    }
    if let Some(view) = node.get("equivalence") {
        let left = extract(&view["left"])?;
        let right = extract(&view["right"])?;
        let text = format!("Forward   ({left}) → ({right})\nBackward  ({right}) → ({left})");
        return Some(json!({
            "contents":{"kind":"plaintext","value":text}, "range":doc.range(range)?,
            "data":{"equivalence":view,"version":doc.version,"revision":doc.revision,
                "snapshot":doc.snapshot,"verified":false}
        }));
    }
    if let Some(view) = node.get("induction") {
        let input = select::node(&report, &view["input"])?["name"].as_str()?;
        let text = if range == select::span(&view["baseLabel"])? {
            format!("Base case\nProve the claim for {input} = 0")
        } else if range == select::span(&view["stepLabel"])? {
            let k = select::node(&report, &view["predecessor"])?["name"].as_str()?;
            let prior = select::node(&report, &view["hypothesis"])?["name"].as_str()?;
            format!("Induction step\n{prior} assumes the claim for {input} = {k}\nProve it for {input} = {k} + 1")
        } else {
            format!("Natural number induction on {input}\nBase case and successor step")
        };
        return Some(json!({
            "contents":{"kind":"plaintext","value":text},
            "range":doc.range(range)?,
            "data":{"induction":view,"version":doc.version,"revision":doc.revision,
                "snapshot":doc.snapshot,"verified":false}
        }));
    }
    if let Some(view) = node.get("finite") {
        let upper = extract(&view["upper"])?;
        let text = match node["form"].as_str()? {
            "finiteSum" => {
                let index = select::node(&report, &view["index"])?["name"].as_str()?;
                let body = extract(&view["body"])?;
                format!("0 ≤ {index} < {upper}\nFinset.sum over Fin({upper})\n{body}")
            }
            "finiteAccess" => {
                let index = extract(&view["index"])?;
                let element = extract(&view["element"])?;
                let proof = extract(&view["proof"]).unwrap_or("literal bound");
                format!("0 ≤ {index} < {upper}\n{element}\nby {proof}")
            }
            "finiteType" => format!("Fin({upper})\nNatural numbers below {upper}"),
            _ => return None,
        };
        return Some(json!({
            "contents":{"kind":"plaintext","value":text},
            "range":doc.range(range)?,
            "data":{"finite":view,"version":doc.version,"revision":doc.revision,
                "snapshot":doc.snapshot,"verified":false}
        }));
    }
    if let Some(view) = node.get("equality") {
        let left = extract(&view["left"])?;
        let right = extract(&view["right"])?;
        let reason = extract(&view["reason"])?;
        let mut lines = vec![format!("{left} = {right}"), format!("by {reason}")];
        for law in view["laws"].as_array()? {
            let usage = select::node(&report, law)?;
            let owner = select::node(&report, &usage["structure"])?;
            let carrier = select::node(&report, &usage["carrier"])?;
            lines.push(format!(
                "{}.{} ({} {})",
                owner["name"].as_str()?,
                usage["form"].as_str()?,
                owner["algebra"]["structure"].as_str()?,
                carrier["name"].as_str()?
            ));
        }
        return Some(json!({
            "contents":{"kind":"plaintext","value":lines.join("\n")},
            "range":doc.range(range)?,
            "data":{"link":node["id"],"number":node["number"],"laws":view["laws"],
                "version":doc.version,"revision":doc.revision,"snapshot":doc.snapshot,"verified":false}
        }));
    }
    if let Some(view) = node.get("inclusion") {
        let x = select::node(&report, &node["element"])?["name"].as_str()?;
        let h = select::node(&report, &node["premise"])?["name"].as_str()?;
        let from = extract(&view["from"])?;
        let to = extract(&view["to"])?;
        let direction = node["direction"].as_str()?;
        let expanded = format!("{direction} {h}\n{x} ∈ ({from}) → {x} ∈ ({to})");
        return Some(json!({
            "contents":{"kind":"plaintext","value":expanded},
            "range":doc.range(range)?,
            "data":{"branch":node["id"],"direction":direction,"element":node["element"],
                "premise":node["premise"],"from":from,"to":to,
                "version":doc.version,"revision":doc.revision,"snapshot":doc.snapshot,"verified":false}
        }));
    }
    let node = node.get("bounded")?;
    let x = select::node(&report, &node["binder"])?["name"].as_str()?;
    let q = node["quantifier"].as_str()?;
    let op = node["connective"].as_str()?;
    let set = extract(&node["set"])?;
    let predicate = extract(&node["predicate"])?;
    let membership = format!("{x} ∈ {set}");
    let expanded = format!("{q} {x}, ({membership}) {op} ({predicate})");
    Some(json!({
        "contents":{"kind":"plaintext","value":expanded},
        "range":doc.range(range)?,
        "data":{"bounded":node,"membership":membership,"predicate":predicate,
            "version":doc.version,"revision":doc.revision,"snapshot":doc.snapshot,"verified":false}
    }))
}

pub(super) fn hover(doc: &Document, byte: usize) -> Option<Value> {
    if let Some(view) = library_view(doc, byte) {
        return Some(view);
    }
    let report = completion::inspect(&doc.source, &doc.unit, doc.budget);
    let line = doc.lines.position(&doc.source, byte)?["line"].as_u64()? + 1;
    let mut owner = None;
    for entry in select::items(&report["completion"]["entries"]) {
        let [start, end] = select::span(&entry["source"])?;
        if !(start..end).contains(&byte) {
            continue;
        }
        let declaration = entry["declaration"].as_str()?;
        if owner
            .replace(declaration)
            .is_some_and(|other| other != declaration)
        {
            return None;
        }
    }
    let declaration = owner?;
    let view = select::select(
        &doc.source,
        &doc.unit,
        &report,
        declaration,
        &format!("line:{line}"),
        false,
        doc.budget,
    )
    .ok()?;
    let [a, b] = select::span(&view["source"])?;
    let end = a + doc.source.get(a..b)?.trim_end().len();
    if !(a..end).contains(&byte) {
        return None;
    }
    let mut lines = vec![format!("{} {}", declaration, view["step"].as_str()?)];
    for (field, label) in [
        ("variables", "Variable"),
        ("assumptions", "Premise"),
        ("witnesses", "Witness"),
    ] {
        for (name, term) in view[field].as_object()? {
            lines.push(format!("{label}: {name} : {}", term.as_str()?));
        }
    }
    lines.push(format!("Goal: {}", view["goal"].as_str()?));
    if view["writtenGoal"] != view["goal"] {
        lines.push(format!("As written: {}", view["writtenGoal"].as_str()?));
    }
    let mut data = json!({"step":view["stepId"],"goal":view["typedGoal"],"premises":view["premises"],
        "version":doc.version,"revision":doc.revision,"snapshot":doc.snapshot,"verified":false});
    if let Some(order) = view.get("inequality") {
        for line in order["lines"].as_array()? {
            lines.push(line.as_str()?.to_owned());
        }
        data["inequality"] = order.clone();
    }
    if let Some(chain) = view.get("calculation") {
        let steps = chain.as_array()?;
        if let Some(first) = steps.first() {
            lines.push(format!("Calculation starts at {}", first["from"].as_str()?));
            for step in steps {
                lines.push(format!("  = {}", step["to"].as_str()?));
            }
            data["calculation"] = chain.clone();
        }
    }
    if let Some(casts) = view.get("casts") {
        for cast in casts.as_array()? {
            lines.push(format!(
                "Cast {} ({} → {})",
                cast["written"].as_str()?,
                cast["from"].as_str()?,
                cast["to"].as_str()?
            ));
        }
        data["casts"] = casts.clone();
    }
    Some(
        json!({"contents":{"kind":"plaintext","value":lines.join("\n")},
        "range":doc.range([a,end])?,"data":data}),
    )
}

pub(super) fn diagnostic(doc: &Document, entry: &Value) -> Value {
    let range = select::span(&entry["span"])
        .and_then(|span| doc.range(span))
        .or_else(|| doc.range([0, 0]));
    let mut data = entry.clone();
    data["revision"] = json!(doc.revision);
    data["snapshot"] = json!(doc.snapshot);
    data["version"] = json!(doc.version);
    for suggestion in data["suggestions"].as_array_mut().into_iter().flatten() {
        if let Some(range) = select::span(&suggestion["span"]).and_then(|span| doc.range(span)) {
            suggestion["range"] = range;
        }
    }
    let severity = match entry["severity"].as_str() {
        Some("warning") => 2,
        Some("information" | "info") => 3,
        Some("hint") => 4,
        _ => 1,
    };
    json!({"code":entry["code"],"message":entry["message"],"source":"lath","severity":severity,
        "range":range,"data":data})
}

pub(super) fn diagnostics(doc: &Document, reply: &Value) -> Value {
    let report = &reply["result"];
    let state = match (reply["exitCode"].as_u64(), report["state"].as_str()) {
        (Some(0), Some("verified"))
            if report["verified"] == true
                && report["revision"] == doc.revision
                && report["unit"] == doc.unit
                && report["audit"]["audited"] == true
                && report["statementPreserved"] == true
                && reply["diagnostics"] == json!([]) =>
        {
            "verified"
        }
        (Some(1), Some(state @ ("incomplete" | "conditional" | "rejected")))
            if report["verified"] == false =>
        {
            state
        }
        (Some(2), _) => "rejected",
        _ => "unavailable",
    };
    let mut result = doc.status(state);
    let mut entries = select::items(&reply["diagnostics"])
        .iter()
        .map(|entry| diagnostic(doc, entry))
        .collect::<Vec<_>>();
    // A library document still needs a project. The local reader can
    // identify a dimension error even when that project is unavailable.
    if state == "rejected"
        && entries.len() == 1
        && entries[0]["code"] == "module.environment"
        && doc.source.contains("Fin")
    {
        if let Ok(local) = crate::mir::library::compile(&doc.source) {
            for issue in select::items(&local["diagnostics"]) {
                if matches!(
                    issue["code"].as_str(),
                    Some("index.dimension" | "family.dimension")
                ) {
                    entries.insert(0, diagnostic(doc, issue));
                }
            }
        }
    }
    if state != "verified" && entries.is_empty() {
        entries.push(diagnostic(doc, &json!({"code":"evidence.missing","message":"Verification did not return complete evidence","span":null})));
    }
    result["diagnostics"] = Value::Array(entries);
    result["obligations"] = json!(select::items(&report["obligations"]));
    let mut declarations = select::items(&report["resolution"]["declarations"]).to_vec();
    for declaration in &mut declarations {
        if let Some(node) = select::node(report, &declaration["id"]) {
            declaration["form"] = node["form"].clone();
        }
        if state == "verified" {
            declaration["state"] = json!("verified");
        }
    }
    result["declarations"] = Value::Array(declarations);
    result
}

// Formatting can return an edit only after the shared service accepted
// the entire change, bound both texts and preserved the proof obligations.
pub(super) fn formatting(doc: &Document, reply: &Value) -> Option<Value> {
    let result = &reply["result"];
    let text = result["text"].as_str()?;
    if reply["exitCode"] != 0
        || result["state"] != "formatted"
        || result["exitCode"] != 0
        || result["revision"] != doc.revision
        || result["formattedRevision"] != sha256(text.as_bytes())
        || result["changed"] != (text != doc.source)
    {
        return None;
    }
    if text == doc.source {
        return Some(json!([]));
    }
    Some(json!([{"range":doc.range([0,doc.source.len()])?,"newText":text}]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assumptions_follow_their_binder_across_the_two_energy_cases() {
        let source =
            include_str!("../../../../../docs/milestones/BestSlope.lath").replace('\n', "\r\n");
        let doc = Document::new("file:///BestSlope.lath", 4, 6, source.clone(), None).unwrap();
        let mut ids = vec![];
        for (name, inside, anchor, premise) in [
            (
                "hs",
                "theorem uniqueBestSlope",
                "hs, positiveSquare",
                "0 < energy(n, x)",
            ),
            ("hs", "theorem flatLoss", "hs, a))", "energy(n, x) = 0"),
            ("ht", "theorem onlySlope", "ht(cross", "optimal(n, x, y, t)"),
        ] {
            let start = source.find(inside).unwrap();
            let binder = start + source[start..].find(&format!("assume {name} :")).unwrap() + 7;
            let site = start + source[start..].find(anchor).unwrap();
            let first = hover(&doc, binder).unwrap();
            let use_site = hover(&doc, site).unwrap();
            assert_eq!(
                use_site["contents"]["value"],
                format!("Assumption  {name} : {premise}")
            );
            assert_eq!(first["data"], use_site["data"]);
            assert_eq!(first["range"], use_site["data"]["declarationRange"]);
            assert_eq!(
                use_site["range"],
                doc.range([site, site + name.len()]).unwrap()
            );
            assert_eq!(use_site["data"]["verified"], false);
            assert_eq!(use_site["data"]["revision"], doc.revision);
            ids.push(use_site["data"]["binder"].clone());
        }
        assert_ne!(ids[0], ids[1]);
        assert!(library_view(&doc, source.find("let n").unwrap() + 4).is_none());
        let invalid = source.replace("hs, positiveSquare", "unknown, positiveSquare");
        let doc = Document::new("file:///BestSlope.lath", 5, 7, invalid.clone(), None).unwrap();
        assert!(library_view(&doc, invalid.find("unknown").unwrap()).is_none());
    }

    #[test]
    fn calculation_hover_expands_the_previous_side_and_names_the_law() {
        let text = include_str!("../../../../../docs/milestones/Calculations.lath");
        let doc = Document::new("file:///Calculations.lath", 3, 5, text.into(), None).unwrap();
        let view = hover(&doc, text.find("p.commutativity(a, b)").unwrap()).unwrap();
        assert_eq!(
            view["contents"]["value"],
            "a * b * c = b * a * c\nby applyMap(t ↦ t * c, p.commutativity(a, b))\np.commutativity (CommSemigroup A)"
        );
        assert_eq!(view["data"]["number"], 2);
        assert_eq!(view["data"]["laws"].as_array().unwrap().len(), 1);
        assert_eq!(view["data"]["verified"], false);
        let other = hover(&doc, text.find("reverse(hz)").unwrap()).unwrap();
        assert_eq!(other["data"]["laws"], json!([]));
        assert_eq!(
            other["contents"]["value"],
            "1 * y = x * z * y\nby applyMap(t ↦ t * y, reverse(hz))"
        );
        assert!(library_view(&doc, text.find("theorem").unwrap()).is_none());
    }

    #[test]
    fn membership_hover_reverses_the_two_sides_with_the_direction() {
        let text = include_str!("../../../../../docs/milestones/Intersections.lath");
        let doc = Document::new("file:///Intersections.lath", 1, 1, text.into(), None).unwrap();
        let left = "preimage(f, U ∩ V)";
        let right = "preimage(f, U) ∩ preimage(f, V)";
        for (step, from, to) in [("forward h", left, right), ("backward k", right, left)] {
            let view = hover(&doc, text.find(step).unwrap()).unwrap();
            assert_eq!(
                view["contents"]["value"],
                format!("{step}\nx ∈ ({from}) → x ∈ ({to})")
            );
            assert_eq!(view["data"]["from"], from);
            assert_eq!(view["data"]["to"], to);
            assert_eq!(view["data"]["verified"], false);
        }
        assert!(library_view(&doc, text.find("commonOutput").unwrap()).is_none());
    }

    #[test]
    fn induction_labels_identify_their_own_branch() {
        let text =
            include_str!("../../../../../docs/milestones/SumLaws.lath").replace('\n', "\r\n");
        let doc = Document::new("file:///SumLaws.lath", 5, 3, text.clone(), None).unwrap();
        for (label, description) in [
            (
                "induction n",
                "Natural number induction on n\nBase case and successor step",
            ),
            ("case zero", "Base case\nProve the claim for n = 0"),
            (
                "case successor k prior",
                "Induction step\nprior assumes the claim for n = k\nProve it for n = k + 1",
            ),
        ] {
            let pos = text.find(label).unwrap();
            let view = hover(&doc, pos).unwrap();
            assert_eq!(view["contents"]["value"], description);
            assert_eq!(view["range"], doc.range([pos, pos + label.len()]).unwrap());
            assert_eq!(view["data"]["verified"], false);
        }
    }

    #[test]
    fn finite_indices_show_the_actual_bound_and_evidence() {
        let text =
            include_str!("../../../../../docs/milestones/FiniteRows.lath").replace('\n', "\r\n");
        let doc = Document::new("file:///FiniteRows.lath", 2, 7, text.clone(), None).unwrap();
        for (fragment, expected) in [
            ("f[k, hk]", "0 ≤ k < n\nA\nby hk"),
            ("xs[2]", "0 ≤ 2 < 3\nℕ\nby literal bound"),
            (
                "∑ i < n, x(i) * y(i)",
                "0 ≤ i < n\nFinset.sum over Fin(n)\nx(i) * y(i)",
            ),
            ("Fin(0)", "Fin(0)\nNatural numbers below 0"),
        ] {
            let view = hover(&doc, text.find(fragment).unwrap()).unwrap();
            assert_eq!(view["contents"]["value"], expected);
            assert_eq!(view["data"]["revision"], doc.revision);
            assert_eq!(view["data"]["verified"], false);
        }
        assert!(library_view(&doc, text.find("by sumThree").unwrap()).is_none());
    }

    #[test]
    fn membership_hover_selects_the_innermost_bound_in_this_revision() {
        let src = include_str!("../../../../../docs/milestones/SetMaps.lath");
        let text = format!(
            "-- 𝔸\n{}",
            src.replace(
                "∀ x ∈ S, f(x) ∈ image(f, S)",
                "∀ x ∈ S, ∃ y ∈ image(f, S), y = f(x)"
            )
        )
        .replace('\n', "\r\n");
        let doc = Document::new("file:///SetMaps.lath", 8, 11, text.clone(), None).unwrap();
        for (fragment, expected) in [
            (
                "∀ x ∈ S, ∃ y",
                "∀ x, (x ∈ S) → (∃ y ∈ image(f, S), y = f(x))",
            ),
            ("∃ y ∈ image", "∃ y, (y ∈ image(f, S)) ∧ (y = f(x))"),
            ("y = f(x)", "∃ y, (y ∈ image(f, S)) ∧ (y = f(x))"),
            ("∃ x ∈ S, f(x)", "∃ x, (x ∈ S) ∧ (f(x) = y)"),
        ] {
            let view = hover(&doc, text.find(fragment).unwrap()).unwrap();
            assert_eq!(view["contents"]["value"], expected);
            assert_eq!(view["data"]["revision"], doc.revision);
            assert_eq!(view["data"]["verified"], false);
        }
        assert!(library_view(&doc, text.find("take x").unwrap()).is_none());
    }

    #[test]
    fn source_backed_goal_and_highlighting() {
        let text =
            "-- 𝔸\r\nlemma keep\r\nlet x : ℕ\r\nshow x = x\r\nproof\r\nby ?reason\r\nend\r\n";
        let doc = Document::new("file:///keep.lath", 1, 1, text.into(), None).unwrap();
        let view = hover(&doc, text.find('?').unwrap()).unwrap();
        assert!(view["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("Goal: x = x"));
        assert_eq!(view["data"]["verified"], false);
        assert_eq!(view["range"]["start"], json!({"line":5,"character":0}));
        assert!(hover(&doc, 0).is_none());
        let tokens = tokens(&doc).unwrap();
        let roles = tokens["data"]
            .as_array()
            .unwrap()
            .chunks_exact(5)
            .map(|r| r[3].as_u64().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(roles, [4, 0, 7, 0, 1, 3, 6, 0, 1, 3, 1, 0, 0, 8, 0]);
        assert_eq!(
            &tokens["data"].as_array().unwrap()[..10],
            json!([0, 0, 5, 4, 0, 1, 0, 5, 0, 0]).as_array().unwrap()
        );
    }
}
