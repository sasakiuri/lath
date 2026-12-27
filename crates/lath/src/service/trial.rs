//! Read-only trial of a single proof line. A separate draft proof may
//! discharge just that obligation, never the containing manuscript.
use super::{
    compare,
    select::{self, items, locate, node, span, Step},
    Fault,
};
use crate::{completion, mir, parser, worker::Worker};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn replace(
    source: &str,
    report: &Value,
    step: &Step<'_>,
    replacement: &str,
) -> Result<(String, Value), Fault> {
    let [start, end] = span(&step.entry["source"])
        .ok_or_else(|| Fault::new("step.missing", "Missing source range"))?;
    let invalid = || {
        Fault::new(
            "edit.unsafe",
            "Expected one proof step without comments or line breaks",
        )
        .at([start, end])
    };
    let line = source[..start].rfind('\n').map_or(0, |i| i + 1);
    let limit = source[start..]
        .find('\n')
        .map_or(source.len(), |n| start + n);
    let text = &source[line..limit];
    let code = text.split_once("--").map_or(text, |(s, _)| s);
    let indent = &code[..code.len() - code.trim_start().len()];
    if source[start..end].trim_end().contains('\n')
        || replacement.trim().is_empty()
        || replacement.contains("--")
        || replacement.contains(|c: char| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}'))
    {
        return Err(invalid());
    }
    let replacement = replacement.trim();
    let form = node(report, &step.entry["step"])
        .and_then(|r| r["form"].as_str())
        .ok_or_else(invalid)?;
    let accepts = |rule| parser::parse(replacement, rule).is_ok_and(|tree| tree.complete);
    let insert = match form {
        "comparison" if accepts("nextStep") => String::new(),
        "have" if accepts("fact") => String::new(),
        "by" | "conclusion" if accepts("finish") => String::new(),
        "by" | "conclusion" if accepts("nextStep") => {
            let newline = if text.ends_with('\r') { "\r\n" } else { "\n" };
            format!("calculation{newline}{indent}  ")
        }
        _ => return Err(invalid()),
    };
    let mut changed = source.to_owned();
    let from = line + indent.len();
    let to = line + code.trim_end().len();
    let proposed = format!("{insert}{replacement}");
    let original = source.get(from..to).ok_or_else(invalid)?;
    changed.replace_range(from..to, &proposed);
    if !parser::parse(&changed, "document")?.complete {
        return Err(invalid());
    }
    Ok((
        changed,
        json!({"span":[from,to],"before":original,"after":proposed,"class":"review"}),
    ))
}

fn impacted(before: &Value, after: &Value, name: &str) -> BTreeSet<String> {
    let mut set = BTreeSet::from([name.to_owned()]);
    for report in [before, after] {
        for d in items(&report["resolution"]["declarations"]) {
            if items(&d["dependencies"])
                .iter()
                .any(|dep| dep.as_str().is_some_and(|n| set.contains(n)))
            {
                if let Some(n) = d["name"].as_str() {
                    set.insert(n.to_owned());
                }
            }
        }
    }
    set
}

pub(super) fn only_holes(report: &Value) -> bool {
    report["state"] == "incomplete"
        && !items(&report["diagnostics"]).is_empty()
        && items(&report["diagnostics"]).iter().all(|d| {
            matches!(
                d["code"].as_str(),
                Some("proof.hole" | "proof.incomplete_dependency")
            )
        })
}

fn unchanged(before: &Value, after: &Value, step: &Value) -> bool {
    let old = select::holes(before);
    let pending = select::holes(after);
    !pending.is_empty()
        && old.len() == pending.len() + 1
        && old
            .iter()
            .filter(|h| h["stepId"] != *step)
            .eq(pending.iter())
}

// Reconstructed parameters have fresh syntax identities. Map only the
// explicitly paired binders. Keep every global reference unchanged.
fn aligned(left: &Value, right: &Value, ids: &BTreeMap<&str, &str>) -> bool {
    fn rebind(term: &mut Value, ids: &BTreeMap<&str, &str>) {
        if term[0] == "reference" {
            if let Some(key) = term[2].as_str().and_then(|k| ids.get(k)) {
                term[2] = json!(key);
            }
        } else if let Some(parts) = term.as_array_mut() {
            for part in parts.iter_mut().skip(2) {
                rebind(part, ids);
            }
        }
    }
    let mut renamed = left.clone();
    rebind(&mut renamed, ids);
    mir::alpha(&renamed, right)
}

pub(super) fn same_scope(
    original: &Value,
    selected: &Value,
    isolated: &Value,
    entry: &Value,
) -> Option<()> {
    let a = selected["context"].as_array()?;
    let b = entry["context"].as_array()?;
    if a.len() != b.len() {
        return None;
    }
    let mut ids = BTreeMap::new();
    for (from, to) in a.iter().zip(b) {
        let x = node(original, from)?;
        let y = node(isolated, to)?;
        if x["name"] != y["name"] || x["type"] != y["type"] {
            return None;
        }
        ids.insert(from.as_str()?, to.as_str()?);
    }
    if !aligned(&selected["goal"], &entry["goal"], &ids) {
        return None;
    }
    let assumptions = entry["premises"].as_object()?;
    for (id, prop) in selected["premises"].as_object()? {
        let renamed = ids.get(id.as_str()).copied().unwrap_or(id);
        if !aligned(prop, assumptions.get(renamed)?, &ids) {
            return None;
        }
    }
    if assumptions.len() != selected["premises"].as_object()?.len() {
        return None;
    }
    Some(())
}

pub(super) fn context_source(source: &str, report: &Value, entry: &Value) -> Option<String> {
    let declaration = entry["declaration"].as_str()?;
    let names = select::names(report);
    let mut text = String::new();
    // Retain only complete predecessors as source. Their full proofs are
    // replayed alongside the selected goal. No stub is inserted for a hole.
    for (d, origin) in items(&report["resolution"]["declarations"])
        .iter()
        .zip(items(&report["completion"]["declarations"]))
    {
        if d["name"] == declaration {
            break;
        }
        if d["state"] == "pending" {
            let [a, b] = span(&origin["source"])?;
            text.push_str(source.get(a..b)?);
            text.push('\n');
        }
    }
    text.push_str(&format!("theorem {declaration}\n"));
    for id in items(&entry["context"]) {
        let binder = node(report, id)?;
        let name = binder["name"].as_str()?;
        match binder["role"].as_str()? {
            "parameter" | "quantifier" | "element" => {
                text.push_str(&format!("let {name} : {}\n", binder["type"].as_str()?))
            }
            "premise" => {
                let prop = entry["premises"].get(id.as_str()?)?;
                let statement = select::render(prop, &names, true)?;
                text.push_str(&format!("assume {name} : {statement}\n"));
            }
            // A local derived fact or a case witness cannot be promoted to
            // an assumption just because it appears in a pending context.
            _ => return None,
        }
    }
    Some(text)
}

fn isolate(source: &str, report: &Value, entry: &Value) -> Option<String> {
    let mut text = context_source(source, report, entry)?;
    let goal = select::render(&entry["goal"], &select::names(report), true)?;
    let [a, b] = span(&entry["origin"])?;
    let reason = source.get(a..b)?;
    if !entry["reason"].is_string() || reason.contains(['\n', '\r']) {
        return None;
    }
    text.push_str(&format!("show {goal}\nproof\nby {reason}\nend\n"));
    Some(text)
}

pub(super) fn draft_source<'a>(
    source: &str,
    before: &Value,
    after: &'a Value,
    old: &Step<'_>,
) -> Option<(&'a Value, String)> {
    if after["statementPreserved"] != true
        || !only_holes(before)
        || !only_holes(after)
        || !unchanged(before, after, &old.entry["step"])
    {
        return None;
    }
    let declaration = old.entry["declaration"].as_str()?;
    let selector = format!("s{}", old.ordinal);
    let selected = locate(source, after, declaration, &selector).ok()?.entry;
    if ["goal", "context", "premises"]
        .iter()
        .any(|k| old.entry[*k] != selected[*k])
    {
        return None;
    }
    Some((selected, isolate(source, after, selected)?))
}

pub(super) fn draft_step(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    budget: u16,
    before: &Value,
    after: &Value,
    old: &Step<'_>,
) -> Option<Value> {
    let (selected, draft) = draft_source(source, before, after, old)?;
    let declaration = old.entry["declaration"].as_str()?;
    let selector = format!("s{}", old.ordinal);
    let proof = completion::verify(worker, &draft, unit, budget);
    let isolated = locate(&draft, &proof, declaration, "s1").ok()?.entry;
    same_scope(after, selected, &proof, isolated)?;
    if selected["name"] != isolated["name"] {
        return None;
    }
    let mut outcome = json!({"step":selector,"declaration":declaration,"statement":selected["goal"],
        "revision":after["revision"],"source":draft,"state":proof["state"],"verified":proof["verified"]});
    outcome["report"] = proof;
    Some(outcome)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    declaration: &str,
    selector: &str,
    replacement: &str,
    budget: u16,
    draft: bool,
) -> Result<Value, Fault> {
    let (baseline, mut before) = compare::freeze(worker, source, unit, budget);
    let old = locate(source, &before, declaration, selector)?;
    let (changed, diff) = replace(source, &before, &old, replacement)?;
    let mut after = completion::verify(worker, &changed, unit, budget);
    compare::apply(worker, &mut after, &changed, unit, baseline);
    let audit = if draft {
        draft_step(worker, &changed, unit, budget, &before, &after, &old)
    } else {
        None
    };
    let old_holes = select::holes(&before);
    let new_holes = select::holes(&after);
    let delta = json!({
        "added":new_holes.iter().filter(|h|!old_holes.contains(h)).collect::<Vec<_>>(),
        "removed":old_holes.iter().filter(|h|!new_holes.contains(h)).collect::<Vec<_>>()
    });
    before["obligations"] = Value::Array(old_holes);
    after["obligations"] = Value::Array(new_holes);
    let mut report = json!({"revision":before["revision"],"source":changed,"applied":false,"diff":diff,
        "verified":after["verified"],"state":after["state"],"diagnostics":after["diagnostics"],
        "axiomDelta":after["axiomDelta"],"dependencyDelta":after["dependencyDelta"],
        "obligationDelta":delta,"impacted":impacted(&before,&after,declaration)});
    if before["state"] == "unavailable"
        || audit.as_ref().is_some_and(|a| a["state"] == "unavailable")
    {
        report["state"] = json!("unavailable");
        report["verified"] = json!(false);
    }
    report["before"] = before;
    report["after"] = after;
    report["stepAudit"] = audit.unwrap_or_default();
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    const BOUND: &str = include_str!("../../../../examples/strict_bound.lath");

    #[test]
    fn one_line_keeps_unrelated_bytes() {
        let source = BOUND
            .replace("by hab", "by ?first -- λ")
            .replace('\n', "\r\n");
        let r = completion::inspect(&source, "A", 64);
        let step = locate(&source, &r, "strict_bound", "?first").unwrap();
        let (fixed, diff) = replace(&source, &r, &step, "a ≤ b  by hab").unwrap();
        assert_eq!(diff["before"], "a ≤ b  by ?first");
        assert_eq!(diff["after"], "a ≤ b  by hab");
        assert_eq!(fixed, source.replace("?first", "hab"));
        for bad in [
            "",
            "assume h : a ≤ b",
            "a ≤ b by hab\nend",
            "a ≤ b by hab -- text",
            "a ≤ b by hab\r",
        ] {
            assert!(replace(&source, &r, &step, bad).is_err());
        }
    }

    #[test]
    fn isolated_draft_preserves_the_other_goal() {
        let source = BOUND
            .replace("by hab", "by ?first")
            .replace("by hbc", "by ?last");
        let r = completion::inspect(&source, "A", 64);
        let step = locate(&source, &r, "strict_bound", "?first").unwrap();
        for reason in ["hab", "auto"] {
            let fixed = source.replace("?first", reason);
            let after = completion::inspect(&fixed, "A", 64);
            assert!(unchanged(&r, &after, &step.entry["step"]));
            let new = locate(&fixed, &after, "strict_bound", "s1").unwrap();
            let projected = isolate(&fixed, &after, new.entry).unwrap();
            assert!(!projected.contains("?last"));
            let check = completion::inspect(&projected, "A", 64);
            let target = locate(&projected, &check, "strict_bound", "s1").unwrap();
            assert_eq!(check["state"], "pending", "{}", check["diagnostics"]);
            assert!(same_scope(&after, new.entry, &check, target.entry).is_some());
        }
        let (changed, _) = replace(&source, &r, &step, "a ≤ a by le_refl a").unwrap();
        assert!(!unchanged(
            &r,
            &completion::inspect(&changed, "A", 64),
            &step.entry["step"]
        ));
    }
}
