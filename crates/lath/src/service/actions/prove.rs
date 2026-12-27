//! Replay the chosen candidate, or the first complete one, in the unabridged
//! manuscript. The request contains a selector, never a proposed proof.
use super::{items, missing, sha256, Call, Fault, Params, Session};
use crate::{
    completion, mir, parser,
    service::{choices, compare, diagnostics, repair, select, trial},
};
use serde_json::{json, Value};

// The display reference can omit inferred arguments, in particular the
// binder of a local universal premise. Reify the actual substitution and
// explicit proof arguments in binder order. Type numeric operands so that
// a numeral cannot silently switch domains when moved into a reason.
pub(super) fn argument(term: &Value, names: &select::Names<'_>) -> Option<String> {
    let text = select::render(term, names, true)?;
    Some(if term[0] == "reference" {
        text
    } else {
        format!("({text})")
    })
}

fn explicit(before: &Value, search: &Value, candidate: &Value) -> Option<String> {
    let names = select::names(before);
    let name = candidate["name"].as_str()?;
    let mut args = Vec::new();
    let mut proofs = items(&candidate["evidence"]).iter();
    let proof = |id: &Value| names.get(id.as_str()?).map(|s| s.to_string());
    let substitutions = candidate["substitutions"].as_object()?;
    if candidate["kind"] == "local" {
        let mut prop = search["premises"].get(candidate["id"].as_str()?)?;
        let mut supplied = 0;
        while supplied < substitutions.len() || proofs.len() > 0 {
            match prop[0].as_str()? {
                "∀" => {
                    args.push(argument(substitutions.get(prop[2].as_str()?)?, &names)?);
                    supplied += 1;
                    prop = &prop[4];
                }
                "→" => {
                    args.push(proof(proofs.next()?)?);
                    prop = &prop[3];
                }
                _ => return None,
            }
        }
    } else {
        if name == "And.intro" {
            return Some(format!(
                "conjunction {} {}",
                proof(proofs.next()?)?,
                proof(proofs.next()?)?
            ));
        }
        if !mir::is_library(name) {
            return None;
        }
        // Only explicitly admitted library heads can enter a reason. Their
        // remaining scalar operands are implicit in their proof arguments.
        let operands: &[&str] = match name {
            "Set.Subset.refl" => &["A"],
            "add_assoc" | "mul_assoc" => &["a", "b", "c"],
            "add_comm" | "mul_comm" => &["a", "b"],
            "le_refl" | "Eq.refl" | "Nat.zero_le" | "add_zero" | "zero_add" | "mul_one"
            | "one_mul" | "sq_nonneg" => &["a"],
            _ => &[],
        };
        for key in operands {
            args.push(argument(substitutions.get(*key)?, &names)?);
        }
        for id in proofs {
            args.push(proof(id)?);
        }
    }
    let mut text = format!("Lean {name}");
    for arg in args {
        text.push(' ');
        text.push_str(&arg);
    }
    Some(text)
}

pub(in crate::service) fn proposal(
    call: &Call,
    before: &Value,
    search: &Value,
    candidate: &Value,
) -> Option<Value> {
    let source = &call.source;
    let [a, b] = select::span(&search["origin"])?;
    let original = source.get(a..b)?;
    let replacement = if candidate["kind"] == "derivation" {
        // A written method, conclusion or since block already selected this
        // exact derivation. For a hole the probe used automatic reasoning.
        if original.starts_with('?') {
            "automatic reasoning".to_owned()
        } else {
            original.to_owned()
        }
    } else {
        if search["reasonId"].is_null() {
            return None;
        }
        if call.candidate_id.is_some()
            && candidate["kind"] == "local"
            && candidate["evidence"] == json!([])
            && candidate["substitutions"] == json!({})
        {
            candidate["name"].as_str()?.to_owned()
        } else {
            explicit(before, search, candidate)?
        }
    };
    Some(json!({"span":[a,b],"before":original,"after":replacement,"class":"review"}))
}

fn substitute(source: &str, diff: &Value) -> Option<String> {
    let [start, end] = select::span(&diff["span"])?;
    let replacement = diff["after"].as_str()?;
    if source.get(start..end)? != diff["before"].as_str()?
        || source.len() - (end - start) + replacement.len()
            > crate::module_files::linux::FILE_LIMIT as usize
    {
        return None;
    }
    let mut changed = source.to_owned();
    changed.replace_range(start..end, replacement);
    Some(changed)
}

fn selected(
    search: &Value,
    candidate: &Value,
    after: &Value,
    changed: &str,
    step: &Value,
) -> Option<()> {
    let entry = select::locate(
        changed,
        after,
        search["declaration"].as_str()?,
        search["step"].as_str()?,
    )
    .ok()?
    .entry;
    if entry["step"] != search["stepId"]
        || entry["reason"] != search["reasonId"]
        || entry["goal"] != search["typedGoal"]
        || entry["premises"] != search["premises"]
    {
        return None;
    }
    if after["state"] != "incomplete" {
        return checked_operands(candidate, after, entry);
    }

    // With another hole open, the whole document can leave every reason
    // unattempted. Require the exact same scope and a checked, isolated
    // step. Compare operand identities in both resolutions.
    if step["verified"] != true {
        return None;
    }
    let proof = &step["report"];
    let isolated = select::locate(
        step["source"].as_str()?,
        proof,
        search["declaration"].as_str()?,
        "s1",
    )
    .ok()?
    .entry;
    trial::same_scope(after, entry, proof, isolated)?;
    if entry["name"] != isolated["name"] {
        return None;
    }
    if candidate["kind"] == "derivation" {
        return checked_operands(candidate, proof, isolated);
    }
    operands(candidate, after, entry)?;
    let mut rebound = candidate.clone();
    let rebind = |id: &mut Value| {
        let index = entry["context"]
            .as_array()?
            .iter()
            .position(|old| old == id)?;
        *id = isolated["context"].get(index)?.clone();
        Some(())
    };
    if candidate["kind"] == "local" {
        rebind(&mut rebound["id"])?;
    }
    for id in rebound["evidence"].as_array_mut()? {
        rebind(id)?;
    }
    checked_operands(&rebound, proof, isolated)
}

fn checked_operands(candidate: &Value, after: &Value, entry: &Value) -> Option<()> {
    if entry["status"] != "checked" || !entry["residual"].is_null() {
        return None;
    }
    operands(candidate, after, entry)
}

fn operands(candidate: &Value, after: &Value, entry: &Value) -> Option<()> {
    if candidate["kind"] == "derivation" {
        let replay = after["derivations"].get(entry["trace"].as_u64()? as usize)?;
        return (entry["term"] == candidate["term"]
            && replay["links"] == candidate["trace"]["links"]
            && replay["root"] == candidate["trace"]["root"])
            .then_some(());
    }
    // The same spelling in a local scope cannot replace a library theorem.
    // Follow the actual head and require each chosen premise, in order.
    let edges = items(&after["resolution"]["mir"]["edges"]);
    let mut uses = edges
        .iter()
        .filter(|edge| edge["from"] == entry["reason"] && edge["role"] == "uses")
        .map(|e| &e["to"]);
    let target = |id: &Value| {
        edges
            .iter()
            .find(|edge| edge["from"] == *id && edge["role"] == "refers")
            .map(|edge| &edge["to"])
    };
    if candidate["kind"] == "local" {
        if target(uses.next()?)? != &candidate["id"] {
            return None;
        }
    } else if candidate["name"] != "And.intro" {
        let head = uses.next()?;
        if !items(&after["resolution"]["libraryUses"]).iter().any(|u| {
            u["id"] == *head && u["reason"] == entry["reason"] && u["name"] == candidate["name"]
        }) {
            return None;
        }
    }
    let selected = uses.filter_map(target).filter(|id| {
        entry["premises"]
            .get(id.as_str().unwrap_or_default())
            .is_some()
    });
    selected.eq(candidate["evidence"].as_array()?).then_some(())
}

fn unresolved(mut search: Value, candidate: Option<Value>) -> Value {
    let (code, cause) = if candidate.is_some() {
        (
            "proof.unsupported",
            "The selected candidate has no admitted direct spelling for this step",
        )
    } else if search["completion"]["status"] == "exhausted" {
        (
            "proof.search_limit",
            "The bounded search exhausted its work allowance",
        )
    } else {
        (
            "proof.unresolved",
            "Search did not find a complete proof candidate",
        )
    };
    let mut issues = vec![json!({"code":code,"message":cause,"span":search["origin"]})];
    issues.extend(items(&search["diagnostics"]).iter().cloned());
    let mut result = json!({"state":"incomplete","verified":false,"applied":false,
        "revision":search["revision"],"diagnostics":issues,"candidate":candidate,"replacement":null});
    result["search"] = search.take();
    result
}

pub(super) fn run(
    session: &mut Session,
    call: &Call,
    p: &Params,
    budget: u16,
) -> Result<Value, Fault> {
    let (source, unit) = (call.source.as_str(), call.unit.as_str());
    let declaration = p
        .declaration
        .as_deref()
        .ok_or_else(|| Fault::params("Missing declaration"))?;
    let selector = p
        .step
        .as_deref()
        .ok_or_else(|| Fault::params("Missing step"))?;
    if let Some(issue) = parser::parse(source, "document")?.diagnostics.first() {
        return Err(
            Fault::new("syntax.unsupported", "Expected a complete Lath document").at(issue.span),
        );
    }
    let mut local = completion::inspect(source, unit, budget);
    diagnostics::locate(&mut local, source);
    let mut search = select::select(source, unit, &local, declaration, selector, true, budget)?;
    choices::attach(call, &local, &mut search)?;
    let Some(candidate) = choices::choose(&search, call.candidate_id.as_deref())? else {
        return Ok(unresolved(search, None));
    };
    let Some(diff) = proposal(call, &local, &search, candidate) else {
        let unsupported = candidate.clone();
        return Ok(unresolved(search, Some(unsupported)));
    };
    let worker = session.worker()?;
    let (baseline, mut before) = compare::freeze(worker, source, unit, budget);
    if before["state"] == "unavailable" {
        return Err(missing());
    }
    let changed = substitute(source, &diff).ok_or_else(missing)?;
    let mut after = completion::verify(worker, &changed, unit, budget);
    compare::apply(worker, &mut after, &changed, unit, baseline);
    diagnostics::locate(&mut before, source);
    diagnostics::locate(&mut after, &changed);
    let mut report = json!({"revision":before["revision"],"applied":false,"verified":after["verified"],
        "state":after["state"],"diagnostics":after["diagnostics"],"replacement":diff["after"],
        "diff":diff,"candidate":candidate,"axiomDelta":after["axiomDelta"],
        "dependencyDelta":after["dependencyDelta"]});
    if after["verified"] == true
        && selected(&search, candidate, &after, &changed, &Value::Null).is_none()
    {
        report["verified"] = json!(false);
        report["state"] = json!("rejected");
        report["diagnostics"] = json!([{"code":"proof.candidate_mismatch","span":search["origin"],
            "message":"Replay did not use the selected evidence"}]);
    }
    // An explicit choice can discharge one hole while unrelated holes
    // remain. Reuse the CLI draft audit. Never promote the document.
    if call.candidate_id.is_some() && after["state"] == "incomplete" {
        let old = select::locate(source, &before, declaration, selector)?;
        if let Some(step) = trial::draft_step(worker, &changed, unit, budget, &before, &after, &old)
        {
            if step["state"] == "unavailable" {
                return Err(missing());
            }
            if selected(&search, candidate, &after, &changed, &step).is_some() {
                report["stepAudit"] = step;
            }
        }
    }
    report["source"] = Value::String(changed);
    report["search"] = search;
    report["before"] = before;
    report["after"] = after;
    Ok(report)
}

pub(super) fn checked(call: &Call, report: &Value) -> bool {
    report["verified"] == true && replayed(call, report)
}

pub(in crate::service) fn replayed(call: &Call, report: &Value) -> bool {
    let search = &report["search"];
    let before = &report["before"];
    let after = &report["after"];
    let Some(source) = report["source"].as_str() else {
        return false;
    };
    let Ok(Some(candidate)) = choices::choose(search, call.candidate_id.as_deref()) else {
        return false;
    };
    let Some(diff) = proposal(call, before, search, candidate) else {
        return false;
    };
    report["applied"] == false
        && choices::matches(call, search, candidate)
        && report["candidate"] == *candidate
        && report["diff"] == diff
        && report["replacement"] == diff["after"]
        && search["unit"] == call.unit
        && search["revision"] == report["revision"]
        && before["unit"] == call.unit
        && before["revision"] == report["revision"]
        && before["state"] != "unavailable"
        && after["baselineRevision"] == report["revision"]
        && after["comparison"]["baselineRevision"] == report["revision"]
        && after["comparison"]["revision"] == sha256(source.as_bytes())
        && after["statementPreserved"] == true
        && after["definitionsPreserved"] == true
        && report["axiomDelta"] == after["axiomDelta"]
        && report["dependencyDelta"] == after["dependencyDelta"]
        && substitute(&call.source, &diff).as_deref() == Some(source)
        && compare::consistent(before, after)
        && (before["verified"] == false
            || repair::audited(before, &call.unit, &call.source).is_ok())
        && after["revision"] == sha256(source.as_bytes())
        && after["unit"] == call.unit
        && after["verified"] == report["verified"]
        && after["state"] == report["state"]
        && selected(search, candidate, after, source, &report["stepAudit"]).is_some()
        && if report["verified"] == true {
            repair::audited(after, &call.unit, source).is_ok()
        } else {
            call.candidate_id.is_some()
                && search["declaration"]
                    .as_str()
                    .zip(search["step"].as_str())
                    .and_then(|(d, s)| select::locate(&call.source, before, d, s).ok())
                    .is_some_and(|old| repair::audited_draft(call, report, source, &old).is_ok())
        }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unreviewed_head_has_no_spelling() {
        let source = "lemma sub\nlet A : Set ℕ\nshow A ⊆ A\nproof\nby ?step\nend";
        let local = completion::inspect(source, "Main.lath", 512);
        let mut search =
            select::select(source, "Main.lath", &local, "sub", "?step", true, 512).unwrap();
        assert_eq!(search["candidates"][0]["name"], "Set.Subset.refl");
        search["candidates"][0]["name"] = json!("Unknown.subset");
        let call = Call {
            source: source.into(),
            ..Default::default()
        };
        let first = choices::choose(&search, None).unwrap().unwrap().clone();
        assert!(proposal(&call, &local, &search, &first).is_none());
        let unsupported = unresolved(search, Some(first));
        assert_eq!(unsupported["diagnostics"][0]["code"], "proof.unsupported");
        assert_eq!(unsupported["verified"], false);
        assert!(unsupported["replacement"].is_null());
    }
}
