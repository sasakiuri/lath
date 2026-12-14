//! Proof-sensitive advice only runs after full verification. Core paths
//! include implicit and instance arguments. A failed subsidiary search gives
//! no information about the truth or consistency of the author's statement.
use super::*;
use crate::{conversion, derive};
use std::collections::HashSet;

pub(super) fn inspect(
    worker: &mut Worker,
    doc: &Document<'_>,
    out: &mut Vec<Value>,
    checks: &mut Vec<Value>,
) {
    let mut space = 32 * 1024 * 1024;
    let mut definitions = String::new();
    for (i, (_, decl)) in doc.owners.values().enumerate() {
        if doc.levels["lint.unused_variable"] != "off"
            || doc.levels["lint.unused_assumption"] != "off"
        {
            unused(doc, decl, i, &mut space, out);
        }
        if decl["form"] == "definition" {
            definitions.push_str(doc.extract(doc.range(decl)));
            definitions.push('\n');
        } else if doc.levels["lint.vacuity"] != "off" {
            contradiction(worker, doc, decl, &definitions, out, checks);
        }
    }
    if doc.levels["lint.procedural"] != "off" || doc.levels["lint.library_names"] != "off" {
        replay(worker, doc, out, checks);
    }
}

fn unused(doc: &Document<'_>, decl: &Value, i: usize, space: &mut usize, out: &mut Vec<Value>) {
    let core = &doc.report["first"]["result"]["declarations"][i];
    if core["name"] != decl["name"] {
        return;
    }
    let header = doc.targets(text(&decl["id"]), "binds");
    let mut parameters = vec![];
    for id in header {
        let binder = doc.nodes[id];
        if binder["role"] != "set_element" {
            parameters.push(json!({"names":[binder["name"]],"premise":binder["role"]=="premise"}));
        }
    }
    let layout = json!({"parameters":parameters});
    let Some(summary) = conversion::natural::summarize(core, &layout, space) else {
        return;
    };
    let mut path = String::from("bodyExpr");
    let mut candidates = Vec::new();
    for id in header {
        let binder = doc.nodes[id];
        if binder["role"] == "set_element" {
            continue;
        }
        let Some(binding) = items(&summary["bindings"]).iter().find(|b| {
            b["path"] == path && b["kind"] == "lambda" && b["sourceName"] == binder["name"]
        }) else {
            return;
        };
        candidates.push((binder, binding));
        path.push_str(".body");
    }
    // A set predicate or an introduced quantifier may have no separate
    // header lambda. Only an unambiguous scoped binder supports a finding.
    for binder in doc.nodes.values().filter(|b| {
        b["kind"] == "binder"
            && matches!(text(&b["role"]), "set_element" | "quantifier")
            && contains(doc.range(decl), doc.range(b))
    }) {
        let mut matches = items(&summary["bindings"])
            .iter()
            .filter(|b| b["name"] == binder["name"]);
        if let (Some(binding), None) = (matches.next(), matches.next()) {
            if binding["kind"] == "lambda" {
                candidates.push((binder, binding));
            }
        }
    }
    for (binder, binding) in candidates {
        if items(&summary["uses"])
            .iter()
            .any(|u| u["binder"] == binding["node"])
        {
            continue;
        }
        let id = text(&binder["id"]);
        let (code, message) = if binder["role"] == "premise" {
            ("lint.unused_assumption","The checked proof does not use this assumption. Review any change to the statement separately.")
        } else {
            if items(&doc.report["resolution"]["mir"]["edges"])
                .iter()
                .any(|e| e["role"] == "refers" && e["to"] == id)
            {
                continue;
            }
            ("lint.unused_variable","This variable has no use in the statement or checked body, including implicit arguments.")
        };
        let issue = doc.finding(
            code,
            doc.range(binder),
            message,
            json!({"binder":id,"proofIndex":i,
            "core":binding,"uses":[],"root":core["bodyExpr"]["root"]}),
        );
        doc.add(out, issue);
    }
}

fn record(checks: &mut Vec<Value>, kind: &str, source: &str, report: &Value) -> usize {
    let index = checks.len();
    checks.push(json!({"kind":kind,"source":source,"unit":report["unit"],
        "revision":report["revision"],"verified":report["verified"],
        "completion":report["completion"],"audit":report["audit"]["comparison"],
        "declarations":report["first"]["result"]["declarations"],
        "auxiliaryEvidence":report["first"]["result"]["auxiliaryEvidence"]}));
    index
}

fn unavailable(doc: &Document<'_>, out: &mut Vec<Value>, span: Span, check: &Value) {
    out.push(json!({"code":"lint.unavailable","category":"evidence","severity":"error",
        "file":doc.unit,"span":span,"message":"Evidence became unavailable during a subsidiary check.",
        "evidence":{"issues":check["diagnostics"]},"suggestions":[],"related":[]}));
}

// Copy the exact parameter and premise prefix. Never include a proof step,
// a prior theorem or the author's conclusion in a contradiction search.
fn contradiction(
    worker: &mut Worker,
    doc: &Document<'_>,
    decl: &Value,
    defs: &str,
    out: &mut Vec<Value>,
    checks: &mut Vec<Value>,
) {
    let header = doc.targets(text(&decl["id"]), "binds");
    if !header.iter().any(|key| doc.nodes[key]["role"] == "premise") {
        return;
    }
    let children = items(&doc.syntax[text(&decl["origin"])]["children"]);
    let Some(statement) = children.get(1).and_then(|s| doc.syntax.get(text(s))) else {
        return;
    };
    if statement["kind"] != "statement" {
        return;
    }
    let parts = items(&statement["children"]);
    let name = doc.at(text(&parts[0]));
    let show = doc.at(text(&parts[parts.len() - 3]));
    let prefix = doc.extract([doc.range(decl)[0], show[0]]);
    let query = format!("{defs}{prefix}show ⊥\nproof\n  by automatic reasoning\nend\n");
    let g = json!(["⊥", "Prop"]);
    let original = doc.entries().iter().find(|e| {
        e["declaration"] == decl["name"]
            && e["goal"] == g
            && e["status"] == "checked"
            && items(&e["context"])
                .iter()
                .map(text)
                .eq(header.iter().copied())
    });
    let (proof, source);
    let (report, entry) = if let Some(entry) = original {
        source = doc.source;
        (doc.report, entry)
    } else {
        source = &query;
        if completion::inspect(&query, doc.unit, doc.budget())["state"] != "pending" {
            return;
        }
        proof = completion::verify(worker, &query, doc.unit, doc.budget());
        if proof["state"] == "unavailable" {
            unavailable(doc, out, name, &proof);
            return;
        }
        if proof["verified"] != true || proof["completion"]["evidence"] != "checked" {
            return;
        }
        let [entry] = items(&proof["completion"]["entries"]) else {
            return;
        };
        if entry["declaration"] != decl["name"]
            || entry["goal"] != g
            || entry["status"] != "checked"
        {
            return;
        }
        (&proof, entry)
    };
    let index = record(checks, "contradiction", source, report);
    let mut issue = doc.finding(
        "lint.vacuity",
        name,
        "These premises imply a contradiction. Review them before relying on this conclusion.",
        json!({"check":index,"goal":g,"term":entry["term"],"premises":entry["premises"]}),
    );
    issue["related"] = Value::Array(
        header
            .iter()
            .filter(|id| doc.nodes[**id]["role"] == "premise")
            .map(|id| related(doc.unit, doc.range(doc.nodes[id]), "Assumption in scope"))
            .collect(),
    );
    doc.add(out, issue);
}

struct Replacement<'a> {
    block: &'a str,
    position: usize,
    declaration: &'a str,
    head: &'a str,
    range: Span,
    phrase: &'static str,
}

fn proposals<'a>(doc: &'a Document<'_>) -> Vec<Replacement<'a>> {
    let library = items(&doc.report["resolution"]["libraryUses"]);
    // The ordered step edges belong to a single linear block, calculation
    // or branch. Adjacent obligations in the flattened report can straddle
    // a branch boundary or skip an action with no proof obligation.
    let mut positions = HashMap::new();
    for (&(owner, role), steps) in &doc.edges {
        if role == "step" {
            for (position, &id) in steps.iter().enumerate() {
                positions.insert(id, (owner, position));
            }
        }
    }
    doc.entries()
        .iter()
        .filter_map(|e| {
            let &(block, position) = positions.get(text(&e["step"]))?;
            let reason = text(&e["reason"]);
            let first = library.iter().find(|l| l["reason"] == reason)?;
            let head = text(&first["name"]);
            let words = text(&e["name"])
                .strip_prefix("Lean ")
                .unwrap_or(text(&e["name"]));
            if words.split_whitespace().next() != Some(head) {
                return None;
            }
            Some(Replacement {
                block,
                position,
                declaration: text(&e["declaration"]),
                head,
                range: span(&e["origin"])?,
                phrase: derive::phrase(head)?,
            })
        })
        .collect()
}

fn revise(doc: &Document<'_>, changes: &[Replacement<'_>]) -> String {
    let mut result = String::new();
    let mut cursor = 0;
    for edit in changes {
        result.push_str(doc.extract([cursor, edit.range[0]]));
        result.push_str(edit.phrase);
        cursor = edit.range[1];
    }
    result.push_str(&doc.source[cursor..]);
    result
}

fn replay(worker: &mut Worker, doc: &Document<'_>, out: &mut Vec<Value>, checks: &mut Vec<Value>) {
    let mut proposals = proposals(doc);
    if proposals.len() < 2 {
        return;
    }
    // Exclude a reason if the planner selects an alternate proof. Recheck
    // the entire edited manuscript, including all unrelated declarations.
    let mut source = revise(doc, &proposals);
    let trial = completion::inspect(&source, doc.unit, doc.budget());
    if trial["emission"]["code"] != doc.report["emission"]["code"] {
        proposals.retain(|edit| {
            let candidate = revise(doc, std::slice::from_ref(edit));
            let result = completion::inspect(&candidate, doc.unit, doc.budget());
            result["emission"]["code"] == doc.report["emission"]["code"]
        });
        if proposals.len() < 2 {
            return;
        }
        source = revise(doc, &proposals);
    }
    let result = completion::verify(worker, &source, doc.unit, doc.budget());
    if result["state"] == "unavailable" {
        unavailable(doc, out, proposals[0].range, &result);
        return;
    }
    if result["verified"] != true
        || result["completion"]["evidence"] != "checked"
        || conversion::equivalent(&doc.report["first"]["result"], &result["first"]["result"])
            .is_err()
    {
        return;
    }
    let index = record(checks, "replay", &source, &result);
    let mut pending = proposals.as_slice();
    while let Some(first) = pending.first() {
        let length = pending
            .iter()
            .take_while(|p| p.declaration == first.declaration)
            .count();
        let (local, rest) = pending.split_at(length);
        if local.iter().map(|p| p.head).collect::<HashSet<_>>().len() >= 2 {
            issue(
                doc,
                out,
                index,
                local,
                "lint.library_names",
                "These library applications have equivalent mathematical readings.",
            );
        }
        let mut consecutive = local;
        while !consecutive.is_empty() {
            let count = run_length(consecutive);
            if count >= 2 {
                issue(doc,out,index,&consecutive[..count],"lint.procedural","Consecutive applications can be expressed as mathematical steps with the same checked proof.");
            }
            consecutive = &consecutive[count..];
        }
        pending = rest;
    }
}

fn run_length(edits: &[Replacement<'_>]) -> usize {
    let Some(first) = edits.first() else {
        return 0;
    };
    edits
        .iter()
        .enumerate()
        .take_while(|(i, p)| p.block == first.block && p.position == first.position + i)
        .count()
}

fn issue(
    doc: &Document<'_>,
    out: &mut Vec<Value>,
    index: usize,
    edits: &[Replacement<'_>],
    code: &str,
    message: &str,
) {
    let mut row = doc.finding(
        code,
        edits[0].range,
        message,
        json!({"check":index,
        "applications":edits.iter().map(|e|e.head).collect::<Vec<_>>(),
        "phrases":edits.iter().map(|e|e.phrase).collect::<Vec<_>>()}),
    );
    row["related"] = Value::Array(
        edits
            .iter()
            .skip(1)
            .map(|e| related(doc.unit, e.range, "Further application"))
            .collect(),
    );
    row["suggestions"] = Value::Array(
        edits
            .iter()
            .map(|e| doc.suggestion(e.range, e.phrase))
            .collect(),
    );
    doc.add(out, row);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn consecutive_applications_respect_proof_blocks() {
        for (body, expected) in [
            (
                "show b = a ∧ b = a
proof
  first part
    by Lean Eq.symm h
  second part
    by Lean Eq.symm h",
                1,
            ),
            (
                "show a = b
proof
  have k : b = a by Lean Eq.symm h
  by Lean Eq.symm k",
                2,
            ),
        ] {
            let source = format!(
                "lemma reversed
  let a, b : ℕ
  assume h : a = b
  {body}
end
"
            );
            let result = completion::inspect(&source, "Control.lath", 512);
            assert_eq!(result["state"], "pending", "{}", result["diagnostics"]);
            let receipt = json!({});
            let doc = Document::new(&source, &result, &receipt);
            let edits = proposals(&doc);
            assert_eq!(edits.len(), 2);
            assert_eq!(run_length(&edits), expected);
        }
    }
}
