//! Rebuild a calculation from the shared simplification plan. Each offered
//! equality has its own proof and its own occurrence selector. No client
//! supplies a chain, proof term, or replacement source.

use super::{items, missing, sha256, Call, Fault, Params, Session};
use crate::{
    completion,
    derive::simplify::{plan, Link, Sequence},
    parser,
    service::{compare, repair, select, trial},
};
use serde_json::{json, Value};

struct Proposal {
    summary: Value,
    changed: String,
    diff: Value,
    prefixes: Vec<String>,
}

struct Writing<'a> {
    names: select::Names<'a>,
    facts: Vec<String>,
    links: Vec<Value>,
}

impl Writing<'_> {
    fn expression(&self, term: &Value) -> Result<String, Fault> {
        // Moving a purely numeric subexpression into its own fact removes
        // the surrounding type constraint. Keep real numerals explicit.
        fn anchored(term: &Value) -> bool {
            match term[0].as_str() {
                Some("reference") => true,
                Some("+" | "*" | "=") => anchored(&term[2]) || anchored(&term[3]),
                _ => false,
            }
        }
        let real = term[1] == "ℝ" || term[2][1] == "ℝ";
        select::render(term, &self.names, real && !anchored(term)).ok_or_else(missing)
    }

    fn explain(&mut self, link: &Link, id: String) -> Result<(), Fault> {
        let arg = super::prove::argument(&link.equality[3], &self.names).ok_or_else(missing)?;
        let law = self.expression(&link.equality)?;
        self.facts
            .push(format!("have {id} : {law} by {} {arg}", link.law));
        self.links.push(json!({
            "name":id, "method":link.method, "law":link.law, "equality":law,
            "side":if link.reverse { "right" } else { "left" },
            "direction":if link.reverse { "reverse" } else { "forward" },
            "occurrence":link.occurrence, "count":link.matches, "path":link.path,
            "before":self.expression(&link.before)?, "after":self.expression(&link.after)?,
            "typedEquality":link.equality, "typedBefore":link.before, "typedAfter":link.after,
        }));
        Ok(())
    }

    fn calculation(
        &self,
        indices: &[usize],
        residual: Option<(&Value, &str)>,
    ) -> Result<String, Fault> {
        let mut lines = indices
            .iter()
            .map(|&i| self.facts[i].clone())
            .collect::<Vec<_>>();
        lines.push("calculation".into());
        let mut start = true;
        let mut append = |lhs: &str, rhs: &str, reason: &str| {
            let left = if start {
                format!("{lhs} ")
            } else {
                String::new()
            };
            start = false;
            lines.push(format!("  {left}= {rhs} by {reason}"));
        };
        let mut hole = residual;
        for &i in indices {
            let link = &self.links[i];
            let name = link["name"].as_str().ok_or_else(missing)?;
            let reverse = link["direction"] == "reverse";
            if reverse {
                if let Some((goal, reason)) = hole.take() {
                    append(
                        &self.expression(&goal[2])?,
                        &self.expression(&goal[3])?,
                        reason,
                    );
                }
            }
            let direction = if reverse { " in reverse" } else { "" };
            let reason = format!(
                "substitution using {name}{direction} at occurrence {}",
                link["occurrence"]
            );
            append(
                link["before"].as_str().ok_or_else(missing)?,
                link["after"].as_str().ok_or_else(missing)?,
                &reason,
            );
        }
        if let Some((goal, reason)) = hole {
            append(
                &self.expression(&goal[2])?,
                &self.expression(&goal[3])?,
                reason,
            );
        }
        Ok(lines.join("\n"))
    }
}

fn propose(
    call: &Call,
    before: &Value,
    declaration: &str,
    selector: &str,
    budget: u16,
) -> Result<Proposal, Fault> {
    let old = select::locate(&call.source, before, declaration, selector)?;
    let entry = old.entry;
    let unsupported = || {
        Fault::new(
            "proof.simplification_context",
            "Select a final ‘by ?reason’ for an equality of natural or real sums and products.",
        )
    };
    let hole = entry["name"]
        .as_str()
        .filter(|s| s.starts_with('?'))
        .ok_or_else(unsupported)?;
    if select::node(before, &entry["step"]).is_none_or(|node| node["form"] != "by")
        || !trial::only_holes(before)
    {
        return Err(unsupported());
    }
    let context = trial::context_source(&call.source, before, entry).ok_or_else(unsupported)?;
    let Sequence {
        links,
        remaining,
        status,
    } = plan(before, entry, budget).map_err(|_| unsupported())?;
    let [start, end] = select::span(&entry["source"]).ok_or_else(missing)?;
    let line = call.source[..start].rfind('\n').map_or(0, |p| p + 1);
    let rest = call.source[line..].split('\n').next().ok_or_else(missing)?;
    let indent = &rest[..rest.len() - rest.trim_start().len()];
    let code = rest.split_once("--").map_or(rest, |(s, _)| s).trim_end();
    let (a, b) = (line + indent.len(), line + code.len());
    let original = call.source.get(a..b).ok_or_else(unsupported)?;
    if original.split_whitespace().ne(["by", hole]) || b > end {
        return Err(unsupported());
    }
    let (remaining, status) = if remaining.is_none() && links.is_empty() {
        (Some(entry["goal"].clone()), "unchanged")
    } else {
        (remaining, status)
    };
    let mut writing = Writing {
        names: select::names(before),
        facts: vec![],
        links: vec![],
    };
    let mut counter = 0;
    for link in &links {
        if writing.names.values().any(|&name| name == link.law) {
            return Err(Fault::new(
                "proof.shadowed_identity",
                "A local name hides the identity law.",
            ));
        }
        let id = loop {
            counter += 1;
            let name = format!("identity{counter}");
            if !writing.names.values().any(|&n| n == name) {
                break name;
            }
        };
        writing.explain(link, id)?;
    }
    let split = links.partition_point(|link| !link.reverse);
    let order = (0..split)
        .chain((split..links.len()).rev())
        .collect::<Vec<_>>();
    let mut prefixes = vec![];
    if remaining.is_none() && !links.is_empty() && select::holes(before).len() > 1 {
        let statement = select::render(&entry["goal"], &writing.names, true).ok_or_else(missing)?;
        let proof = writing.calculation(&order, None)?;
        prefixes.push(format!("{context}show {statement}\nproof\n{proof}\nend\n"));
    } else if remaining.is_some() {
        // Verify the closed portions in their original parameter contexts.
        // No proof of the gap is assumed, even in the temporary documents.
        for group in [&order[..split], &order[split..]] {
            if let (Some(&first), Some(&last)) = (group.first(), group.last()) {
                let goal = json!(["=", "Prop", links[first].before, links[last].after]);
                let statement = select::render(&goal, &writing.names, true).ok_or_else(missing)?;
                let proof = writing.calculation(group, None)?;
                prefixes.push(format!("{context}show {statement}\nproof\n{proof}\nend\n"));
            }
        }
    }
    let mut changed = call.source.clone();
    let diff = if links.is_empty() {
        Value::Null
    } else {
        let proof = writing.calculation(&order, remaining.as_ref().map(|g| (g, hole)))?;
        let newline = if rest.ends_with('\r') { "\r\n" } else { "\n" };
        let proposed = proof.replace('\n', &format!("{newline}{indent}"));
        changed.replace_range(a..b, &proposed);
        if !parser::parse(&changed, "document")?.complete {
            return Err(unsupported());
        }
        json!({"span":[a,b],"before":original,"after":proposed,"class":"review"})
    };
    let residual = remaining
        .as_ref()
        .map(|g| writing.expression(g))
        .transpose()?;
    let summary = json!({
        "version":1,"declaration":declaration,"selector":selector,"hole":hole,
        "budget":budget,"work":links.len(),"status":status,"goal":writing.expression(&entry["goal"])?,
        "typedGoal":entry["goal"], "residual":residual,"typedResidual":remaining,
        "links":writing.links,"order":order,
    });
    Ok(Proposal {
        summary,
        changed,
        diff,
        prefixes,
    })
}

// Bind every displayed law to its resolved library head, local equality and
// substitution in the proposed proof. The source is always regenerated.
fn linked(after: &Value, summary: &Value) -> Option<()> {
    let entries = items(&after["completion"]["entries"]);
    let resolved = &after["resolution"];
    for link in items(&summary["links"]) {
        let binding = items(&resolved["mir"]["nodes"])
            .iter()
            .find(|n| n["kind"] == "binder" && n["name"] == link["name"])?;
        let use_id = binding["id"].as_str()?;
        let identity = entries.iter().find(|e| {
            e["declaration"] == summary["declaration"]
                && e["goal"] == link["typedEquality"]
                && items(&resolved["mir"]["edges"]).iter().any(|edge| {
                    edge["from"] == e["step"] && edge["role"] == "binds" && edge["to"] == use_id
                })
                && items(&resolved["libraryUses"])
                    .iter()
                    .any(|u| u["reason"] == e["reason"] && u["name"] == link["law"])
        })?;
        let mut uses = items(&resolved["obligations"])
            .iter()
            .filter(|o| o["replacement"]["equality"] == use_id);
        let selected = uses.next()?;
        let site = &selected["replacement"];
        if uses.next().is_some()
            || identity["reason"].is_null()
            || selected["premises"][use_id] != link["typedEquality"]
            || selected["goal"][2] != link["typedBefore"]
            || selected["goal"][3] != link["typedAfter"]
            || ["direction", "occurrence", "count", "path"]
                .iter()
                .any(|&k| site[k] != link[k])
        {
            return None;
        }
    }
    if !summary["typedResidual"].is_null()
        && !entries.iter().any(|e| {
            e["name"] == summary["hole"]
                && e["goal"] == summary["typedResidual"]
                && e["declaration"] == summary["declaration"]
        })
    {
        return None;
    }
    Some(())
}

fn replayed(call: &Call, report: &Value) -> Option<u8> {
    let before = &report["before"];
    let after = &report["after"];
    let summary = &report["simplification"];
    let budget = u16::try_from(call.receipt["settings"]["budget"].as_u64()?).ok()?;
    let proposal = propose(
        call,
        before,
        summary["declaration"].as_str()?,
        summary["selector"].as_str()?,
        budget,
    )
    .ok()?;
    if proposal.summary != *summary
        || report["source"] != proposal.changed
        || report["applied"] != false
        || proposal.diff != report["diff"]
        || before["unit"] != call.unit
        || before["revision"] != report["revision"]
        || after["unit"] != call.unit
        || after["baselineRevision"] != report["revision"]
        || after["revision"] != sha256(proposal.changed.as_bytes())
        || after["comparison"]["revision"] != after["revision"]
        || after["comparison"]["baselineRevision"] != report["revision"]
        || after["statementPreserved"] != true
        || after["definitionsPreserved"] != true
        || !compare::consistent(before, after)
        || report["verified"] != after["verified"]
        || after["state"] != report["state"]
        || after["diagnostics"] != report["diagnostics"]
    {
        return None;
    }
    linked(after, summary)?;
    let audits = report["prefixAudits"].as_array()?;
    if proposal.prefixes.len() != audits.len() {
        return None;
    }
    for (source, audit) in proposal.prefixes.iter().zip(audits) {
        if audit["source"] != *source {
            return None;
        }
        repair::audited(&audit["report"], &call.unit, source).ok()?;
    }
    if report["verified"] == true && report["exitCode"] == 0 && summary["status"] == "complete" {
        repair::audited(after, &call.unit, &proposal.changed).ok()?;
        Some(0)
    } else if report["verified"] == false
        && report["exitCode"] == 1
        && trial::only_holes(after)
        && (summary["work"] == 0 || !audits.is_empty())
    {
        Some(1)
    } else {
        None
    }
}

pub(super) fn classify(call: &Call, report: &Value) -> u8 {
    replayed(call, report).unwrap_or(3)
}

pub(super) fn run(
    session: &mut Session,
    call: &Call,
    params: &Params,
    budget: u16,
) -> Result<Value, Fault> {
    let declaration = params.declaration.as_deref().ok_or_else(missing)?;
    let selector = params.step.as_deref().ok_or_else(missing)?;
    let worker = session.worker()?;
    let (baseline, before) = compare::freeze(worker, &call.source, &call.unit, budget);
    let proposal = propose(call, &before, declaration, selector, budget)?;
    let mut after = completion::verify(worker, &proposal.changed, &call.unit, budget);
    compare::apply(worker, &mut after, &proposal.changed, &call.unit, baseline);
    if after["verified"] != true && !trial::only_holes(&after) {
        return Err(Fault::unavailable(
            "proof.simplification_replay",
            after["diagnostics"][0]["message"]
                .as_str()
                .unwrap_or("Could not replay this calculation"),
        ));
    }
    let mut audits = Vec::new();
    for source in proposal.prefixes {
        let proof = completion::verify(worker, &source, &call.unit, budget);
        repair::audited(&proof, &call.unit, &source)?;
        audits.push(json!({"source":source, "report":proof}));
    }
    let mut result = json!({
        "revision":before["revision"], "applied":false, "diff":proposal.diff,
        "diagnostics":after["diagnostics"], "state":after["state"], "verified":after["verified"],
    });
    result["source"] = proposal.changed.into();
    result["simplification"] = proposal.summary;
    result["prefixAudits"] = Value::Array(audits);
    result["before"] = before;
    result["after"] = after;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn projection(source: &str, budget: u16) -> Proposal {
        let call = Call {
            unit: "Main.lath".into(),
            source: source.into(),
            ..Default::default()
        };
        let before = completion::inspect(source, &call.unit, budget);
        let proposal = propose(&call, &before, "test", "?reason", budget).unwrap();
        let after = completion::inspect(&proposal.changed, &call.unit, budget);
        assert!(
            linked(&after, &proposal.summary).is_some(),
            "{} {:?}",
            proposal.changed,
            after["diagnostics"]
        );
        proposal
    }

    #[test]
    fn prefixes_preserve_the_goal_and_scope() {
        let source = "lemma test\r\n  let identity1 ∈ ℕ\r\n  show (identity1 + 0) * 1 = identity1\r\nproof\r\n  by ?reason  -- ?reason\r\nend\r\n";
        let none = projection(source, 0);
        assert_eq!(none.changed, source);
        assert!(none.diff.is_null());
        let first = projection(source, 1);
        assert_eq!(first.summary["residual"], "identity1 * 1 = identity1");
        assert_eq!(first.prefixes.len(), 1);
        assert!(!first.prefixes[0].contains('?'));
        let full = projection(source, 2);
        for proposal in [&first, &full] {
            assert!(proposal
                .changed
                .starts_with(source.split("  by").next().unwrap()));
            assert!(proposal
                .changed
                .contains("  have identity2 : identity1 + 0 = identity1"));
            assert!(proposal.changed.ends_with("  -- ?reason\r\nend\r\n"));
            assert!(!proposal.changed.replace("\r\n", "").contains('\n'));
        }
        assert!(full.prefixes.is_empty());
        assert_eq!(full.summary["status"], "complete");
    }

    #[test]
    fn retain_the_domain_of_numeric_identities() {
        let source = "lemma test\nlet x ∈ ℝ\nshow x + (2 + 0) = x + 2\nproof\nby ?reason\nend\n";
        let draft = projection(source, 1);
        assert!(draft.changed.contains("(2 : ℝ)"));
        assert_eq!(draft.summary["links"][0]["law"], "add_zero");
        let repeated =
            "lemma test\nlet x ∈ ℕ\nshow (x + 0) + (x + 0) = x + x\nproof\nby ?reason\nend\n";
        let draft = projection(repeated, 2);
        assert_eq!(draft.summary["links"][0]["count"], 2);
        assert_eq!(draft.summary["links"][1]["count"], 1);
    }

    #[test]
    fn calculation_joins_the_two_directions() {
        let source = "lemma test\nlet x ∈ ℝ\nshow x + 0 = 1 * (0 + x)\nproof\nby ?reason\nend\n";
        let part = projection(source, 2);
        assert_eq!(part.summary["residual"], "x = 1 * x");
        assert_eq!(part.prefixes.len(), 2);
        let full = projection(source, 3);
        assert_eq!(full.summary["order"], json!([0, 2, 1]));
        let after = completion::inspect(&full.changed, "Main.lath", 3);
        let mut bad = full.summary;
        bad["links"][1]["occurrence"] = json!(2);
        assert!(linked(&after, &bad).is_none());
    }
}
