//! Directed equality in a written arithmetic expression. The occurrence is
//! counted on the left, before inspecting the requested right endpoint.

use super::logic::Logic;
use serde_json::{json, Value};

type Check<T> = Result<T, &'static str>;
const CONTEXT: &str = "proof.replacement_context";
const OCCURRENCE: &str = "proof.replacement_occurrence";
const PREMISE: &str = "proof.missing_premise";

pub(super) fn message(code: &str) -> &'static str {
    match code {
        "proof.replacement_ambiguous" => {
            "Choose one matching term on the left with ‘at occurrence N’, counting from 1."
        }
        OCCURRENCE => {
            "No such occurrence on the left. Check the direction and count matches from 1."
        }
        "proof.replacement_result" => {
            "Changing only the selected occurrence does not give the written right side."
        }
        CONTEXT => "Use a nontrivial equality in a written sum or product of naturals or reals.",
        _ => "Cite a local equality that is already in scope.",
    }
}

pub(crate) fn ordinal(digits: &str) -> Option<usize> {
    let index = digits.parse::<usize>().ok()?;
    (index > 0 && index.to_string() == digits).then_some(index)
}

fn request(text: &str, name: &str) -> Check<(bool, Option<usize>)> {
    let words = text.split_whitespace().collect::<Vec<_>>();
    let ["substitution", "using", fact, rest @ ..] = words.as_slice() else {
        return Err(PREMISE);
    };
    if *fact != name {
        return Err(PREMISE);
    }
    let reverse = rest.strip_prefix(&["in", "reverse"]);
    let index = match reverse.unwrap_or(rest) {
        [] => None,
        ["at", "occurrence", n] => Some(ordinal(n).ok_or(OCCURRENCE)?),
        _ => return Err(OCCURRENCE),
    };
    Ok((reverse.is_some(), index))
}

fn one<'a>(ids: &[&'a str]) -> Check<&'a str> {
    match ids {
        [id] => Ok(id),
        _ => Err(CONTEXT),
    }
}

// This fragment has no binders under the cursor. Insist on the resolved
// identities of *all* free variables, including the replacement's operands.
// Never recurse through a lambda, quantifier, local definition or cast.
pub(crate) fn arithmetic(t: &Value, domain: &str, scope: &[Value]) -> bool {
    if t[1] != domain {
        return false;
    }
    match t[0].as_str() {
        Some("number") => true,
        Some("reference") => scope.contains(&t[2]),
        Some("+" | "*") => arithmetic(&t[2], domain, scope) && arithmetic(&t[3], domain, scope),
        _ => false,
    }
}

fn positions(t: &Value, needle: &Value, path: &mut Vec<usize>, sites: &mut Vec<Vec<usize>>) {
    if t == needle {
        sites.push(path.clone());
    } else if matches!(t[0].as_str(), Some("+" | "*")) {
        for i in 0..2 {
            path.push(i);
            positions(&t[2 + i], needle, path, sites);
            path.pop();
        }
    }
}

pub(crate) fn sites(t: &Value, needle: &Value) -> Vec<Vec<usize>> {
    let mut matches = Vec::new();
    positions(t, needle, &mut Vec::new(), &mut matches);
    matches
}

fn source_left<'a>(g: &Logic<'a>, step: &str) -> Check<&'a str> {
    let node = |id: &str| g.nodes.get(id).copied().ok_or(CONTEXT);
    let formula = match node(step)?["form"].as_str() {
        Some("comparison") => return one(g.targets(step, "left")),
        Some("have") => one(g.targets(one(g.targets(step, "binds"))?, "proposition"))?,
        Some("by") => one(g.targets(step, "writtenGoal"))?,
        _ => return Err(CONTEXT),
    };
    let equality = node(formula)?;
    if equality["op"] != "=" {
        return Err(CONTEXT);
    }
    equality["args"][0].as_str().ok_or(CONTEXT)
}

fn unannotated<'a>(g: &Logic<'a>, mut key: &'a str) -> Check<&'a str> {
    // expression() has already checked the depth and excluded cycles.
    while let Some(node) = g.nodes.get(key) {
        if node["op"] != "annotate" {
            return Ok(key);
        }
        key = node["args"][0].as_str().ok_or(CONTEXT)?;
    }
    Err(CONTEXT)
}

fn origin<'a>(g: &Logic<'a>, key: &str) -> Check<&'a Value> {
    let id = g.nodes.get(key).ok_or(CONTEXT)?["origin"]
        .as_str()
        .ok_or(CONTEXT)?;
    g.nodes.get(id).copied().ok_or(CONTEXT)
}

// Intermediate nodes in a left fold may originate at the operator tail.
// Include the left operand as well when reporting the highlighted bytes.
fn span(g: &Logic, id: &str) -> Check<[u64; 2]> {
    let site = &origin(g, id)?["span"];
    let mut bounds = [
        site[0].as_u64().ok_or(CONTEXT)?,
        site[1].as_u64().ok_or(CONTEXT)?,
    ];
    for child in g.nodes[id]["args"].as_array().ok_or(CONTEXT)? {
        let [start, end] = span(g, child.as_str().ok_or(CONTEXT)?)?;
        bounds[0] = bounds[0].min(start);
        bounds[1] = bounds[1].max(end);
    }
    Ok(bounds)
}

pub(super) fn select(g: &Logic, item: &Value, id: &str) -> Check<Value> {
    let usage = one(g.targets(id, "uses"))?;
    let key = one(g.targets(usage, "refers")).map_err(|_| PREMISE)?;
    let context = item["context"].as_array().ok_or(CONTEXT)?;
    let premise = item["premises"].get(key).ok_or(PREMISE)?;
    let fact = g.nodes.get(key).ok_or(PREMISE)?;
    if !context.iter().any(|k| k == key) || fact["type"] != "Proof" || premise[0] != "=" {
        return Err("proof.replacement_equality");
    }
    let (reverse, requested) = request(
        item["name"].as_str().ok_or(PREMISE)?,
        fact["name"].as_str().ok_or(PREMISE)?,
    )?;
    let (from, to) = if reverse {
        (&premise[3], &premise[2])
    } else {
        (&premise[2], &premise[3])
    };
    let goal = &item["goal"];
    let left = &goal[2];
    let domain = left[1].as_str().ok_or(CONTEXT)?;
    if goal[0] != "="
        || !matches!(domain, "ℕ" | "ℝ")
        || from == to
        || ![left, from, to]
            .into_iter()
            .all(|term| arithmetic(term, domain, context))
    {
        return Err(CONTEXT);
    }
    let mut expression = source_left(g, item["step"].as_str().ok_or(CONTEXT)?)?;
    if g.expression(expression)? != *left {
        return Err(CONTEXT);
    }
    let sites = sites(left, from);
    let occurrence = match (requested, sites.len()) {
        (Some(n), total) if n <= total => n,
        (None, 1) => 1,
        (None, total) if total > 1 => return Err("proof.replacement_ambiguous"),
        _ => return Err(OCCURRENCE),
    };
    let path = &sites[occurrence - 1];
    let mut result = left.clone();
    let mut focus = &mut result;
    for &i in path {
        focus = &mut focus[2 + i];
        expression = g.nodes[unannotated(g, expression)?]["args"][i]
            .as_str()
            .ok_or(CONTEXT)?;
    }
    if focus != from {
        return Err(CONTEXT);
    }
    *focus = to.clone();
    if result != goal[3] {
        return Err("proof.replacement_result");
    }
    Ok(json!({
        "equality":key, "use":usage, "domain":domain, "from":from, "to":to,
        "direction":if reverse { "reverse" } else { "forward" },
        "occurrence":occurrence, "count":sites.len(), "path":path, "expression":expression,
        "span":span(g, expression)?, "result":result
    }))
}

pub(crate) fn emit(resolution: &Value, item: &Value, fact: &str) -> Option<String> {
    let graph = Logic::new(&resolution["mir"]);
    let evidence = select(&graph, item, item["reason"].as_str()?).ok()?;
    if item["replacement"] != evidence {
        return None;
    }
    let n = evidence["occurrence"].as_u64()?;
    let arrow = if evidence["direction"] == "reverse" {
        "← "
    } else {
        ""
    };
    Some(format!("by rw (occs := .pos [{n}]) [{arrow}{fact}]"))
}
