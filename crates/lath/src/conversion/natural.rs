//! Mathematical readings from freshly imported, elaborated declarations.
//! A proposal never authorizes itself. Only complete Core replay can select it.

use crate::{
    completion, derive, evidence,
    worker::{Reply, Worker},
};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};

/// Reconstruct and check the entire admitted Lean input.
pub fn from_lean(worker: &mut Worker, source: &str, unit: &str, budget: u16) -> Value {
    super::start(worker, source, unit, super::Rendering::Read, Some(budget))
}

/// Reconstruct the written applications directly. No inference proposal or
/// retry runs. The same closed importer, full replay and audit still apply.
pub fn from_lean_explicit(worker: &mut Worker, source: &str, unit: &str) -> Value {
    super::start(worker, source, unit, super::Rendering::Explicit, Some(0))
}

/// Check exactly the supplied reconstruction. Never replace a mismatched
/// candidate with a different proof, even if the latter would verify.
pub fn compare(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    candidate_lath: &str,
    budget: u16,
) -> Value {
    super::start(
        worker,
        source,
        unit,
        super::Rendering::Compare(candidate_lath),
        Some(budget),
    )
}

/// Check a manuscript, reimport the checked Lean bytes, and verify a reading.
pub fn from_lath(worker: &mut Worker, source: &str, unit: &str, budget: u16) -> Value {
    super::reverse(worker, source, unit, Some(budget))
}

pub(super) fn verify(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    budget: Option<u16>,
    checked: &mut Option<Reply>,
) -> Value {
    match budget {
        Some(limit) => {
            completion::verify_live(worker, source, unit, limit, checked, super::unrepresented)
        }
        None => crate::explicit::verify_live(worker, source, unit, checked, super::unrepresented),
    }
}

fn index(node: &Value, field: &str) -> Option<usize> {
    usize::try_from(node[field].as_u64()?).ok()
}

// Lean elaborates a nondependent have to letFun α motive value continuation.
// Both motive and continuation may bind the same name. Only the final
// argument introduces the proof that later steps are allowed to use.
fn fact_continuation(nodes: &[Value], id: usize) -> Option<usize> {
    let mut head = id;
    for _ in 0..4 {
        head = index(nodes.get(head)?, "function")?;
    }
    if nodes[head]["kind"] != "const" || nodes[head]["name"] != "letFun" {
        return None;
    }
    let continuation = index(&nodes[id], "argument")?;
    (nodes[continuation]["kind"] == "lambda").then_some(continuation)
}

// The same DAG node can occur under different binders or in different proof
// steps. Record each occurrence, limiting the expansion by the path budget.
pub(crate) fn summarize(row: &Value, layout: &Value, space: &mut usize) -> Option<Value> {
    evidence::validate_declaration(row).ok()?;
    let graph = &row["bodyExpr"];
    let nodes = graph["nodes"].as_array()?;
    let mut heads = Vec::with_capacity(nodes.len());
    for (id, node) in nodes.iter().enumerate() {
        let head = if node["kind"] == "app" {
            *heads.get(index(node, "function")?)?
        } else {
            id
        };
        heads.push(head);
    }

    let root = index(graph, "root")?;
    let mut header = HashMap::new();
    let mut slot = root;
    for group in layout["parameters"].as_array()? {
        for name in group["names"].as_array()? {
            let node = nodes.get(slot)?;
            if node["kind"] != "lambda" {
                return None;
            }
            header.insert(slot, (name.as_str()?, group["premise"].as_bool()?));
            slot = index(node, "body")?;
        }
    }
    // A branch brings its own evidence into scope. These names are used
    // only to locate actual scoped bvars, never as substitutes for them.
    let mut local_names = Vec::new();
    for step in layout["steps"].as_array().into_iter().flatten() {
        let words = &step["words"];
        match step["kind"].as_str() {
            Some("rcases") => local_names.extend([words[4].as_str()?, words[6].as_str()?]),
            Some("case") if words[1] == "succ" => local_names.push(words[3].as_str()?),
            Some("case") if words[1] == "intro" => local_names.push(words[2].as_str()?),
            _ => {}
        }
    }
    let mut written_facts = layout["steps"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
        .filter(|(_, s)| matches!(s["kind"].as_str(), Some("have" | "subproof")))
        .peekable();
    let mut continuations = HashMap::new();
    let mut applications = vec![];
    let mut bindings = vec![];
    let mut premises = vec![];
    let mut uses = vec![];
    let mut constants = vec![];
    let mut scopes: Vec<(usize, Option<usize>)> = vec![];
    let mut pending = vec![(root, None, "bodyExpr".to_owned())];
    while let Some((id, scope, path)) = pending.pop() {
        *space = space.checked_sub(96 + path.len())?;
        let node = &nodes[id];
        let kind = node["kind"].as_str()?;
        let mut child = |field: &str, context| -> Option<()> {
            pending.push((index(node, field)?, context, format!("{path}.{field}")));
            Some(())
        };
        match kind {
            "lambda" | "forall" | "let" => {
                let (source, premise) = header
                    .get(&id)
                    .copied()
                    .unwrap_or((node["name"].as_str()?, false));
                let domain = if kind == "let" { "type" } else { "domain" };
                let operator = &nodes[heads[index(node, domain)?]];
                let predicate = (operator["kind"] == "const").then(|| &operator["name"]);
                let mut binding = json!({"node":id,"path":path,"kind":kind,"name":node["name"],
                    "sourceName":source,"domainHead":predicate,
                    "domain":node[domain],"premise":premise,"binderInfo":node["binderInfo"]});
                if let Some(&(step, fact)) = written_facts.peek() {
                    let value = match kind {
                        "let" => Some(format!("{path}.value")),
                        "lambda" => continuations.remove(&path),
                        _ => None,
                    };
                    if let Some(value) = value.filter(|_| fact["words"][1] == source) {
                        binding["fact"] =
                            json!({"step":step,"span":fact["span"],"valuePath":value});
                        written_facts.next();
                    }
                }
                bindings.push(binding);
                let next = scopes.len();
                scopes.push((id, scope));
                if kind == "let" {
                    child("value", scope)?;
                }
                child(domain, scope)?;
                child("body", Some(next))?;
            }
            "app" => {
                let head = heads[id];
                let constant = (nodes[head]["kind"] == "const").then(|| &nodes[head]["name"]);
                if constant.is_some_and(|name| name == "letFun")
                    && fact_continuation(nodes, id).is_some()
                {
                    continuations.insert(
                        format!("{path}.argument"),
                        format!("{path}.function.argument"),
                    );
                }
                applications.push(json!({"node":id,"path":path,"head":head,
                    "constant":constant,"function":node["function"],
                    "argument":node["argument"],"binderInfo":node["binderInfo"]}));
                child("argument", scope)?;
                child("function", scope)?;
            }
            "const" => constants.push(json!({"node":id,"name":node["name"],"path":path})),
            "proj" => child("structure", scope)?,
            "bvar" => {
                let offset = index(node, "index")?;
                *space = space.checked_sub(offset)?;
                let mut cursor = scope?;
                for _ in 0..offset {
                    cursor = scopes.get(cursor)?.1?;
                }
                let binder = scopes.get(cursor)?.0;
                let (source, premise) = header
                    .get(&binder)
                    .copied()
                    .unwrap_or((nodes[binder]["name"].as_str()?, false));
                let mut usage = json!({"node":id,"path":path,"index":offset,"binder":binder,
                    "name":nodes[binder]["name"],"sourceName":source});
                // The scope stack and binding rows grow in lockstep. The cursor
                // identifies this occurrence even if the graph shares a node.
                if let Some(fact) = bindings.get(cursor)?.get("fact") {
                    usage["factStep"] = fact["step"].clone();
                }
                if premise {
                    premises.push(usage.clone());
                }
                uses.push(usage);
            }
            "nat" | "sort" | "string" => {}
            _ => return None,
        }
    }
    if written_facts.next().is_some() {
        return None;
    }
    Some(json!({"name":row["name"],"kind":row["kind"],
        "applications":applications,"bindings":bindings,"premises":premises,
        "uses":uses,"constants":constants,"branchNames":local_names}))
}

// A document may contain several substantial proofs. Each must fit on its
// own and the combined traversal must also fit the document allowance.
pub(crate) fn summarize_within(
    row: &Value,
    layout: &Value,
    document: &mut usize,
    limit: usize,
) -> Option<Value> {
    let start = limit.min(*document);
    let mut remaining = start;
    let result = summarize(row, layout, &mut remaining)?;
    *document -= start - remaining;
    Some(result)
}

pub(super) fn inspect(levels: &Value, original: &Reply, budget: u16) -> Option<Value> {
    let rows = original.result()["declarations"].as_array()?;
    let mut declarations = vec![];
    const PER_DECLARATION: usize = 32 * 1024 * 1024;
    let mut space = 2 * PER_DECLARATION;
    for (i, row) in rows.iter().enumerate() {
        let d = &levels["declarations"][i];
        let mut summary = summarize_within(row, &d["layout"], &mut space, PER_DECLARATION)?;
        summary["span"] = d["span"].clone();
        declarations.push(summary);
    }
    Some(
        json!({"version":1,"budget":budget,"declarations":declarations,
        "decisions":[],"fallback":null}),
    )
}

// A later calculation link cannot take a premise or nested application
// from the proof subtree that justified an earlier link.
fn claimed(path: &str, used: &HashSet<String>) -> bool {
    used.contains(path)
        || path
            .match_indices('.')
            .any(|(i, _)| used.contains(&path[..i]))
}

// Explicitly distinguish a theorem application from a mere mention of a
// library word in source text. Dotted cast syntax elaborates to Iff.mp/mpr
// applied to the cast theorem. The full argument spine remains in the report.
fn site<'a>(
    summary: &'a Value,
    head: &str,
    used: &HashSet<String>,
    evidence: Option<&str>,
) -> Option<&'a str> {
    let reference = crate::target_mir::library(head);
    let constant = reference.strip_prefix("_root_.").unwrap_or(&reference);
    let apps = summary["applications"].as_array()?;
    let mut name = constant;
    let mut cast = None;
    if let Some((base, direction @ ("mp" | "mpr"))) = constant.rsplit_once('.') {
        if base.starts_with("Nat.cast_") || matches!(base, "sub_nonpos" | "sub_nonneg") {
            name = if direction == "mp" {
                "Iff.mp"
            } else {
                "Iff.mpr"
            };
            cast = Some(base);
        }
    }
    apps.iter().find_map(|app| {
        let path = app["path"].as_str()?;
        if app["constant"] != name
            || path.ends_with(".function")
            || claimed(path, used)
            || evidence.is_some_and(|prefix| !inside(prefix, app))
        {
            return None;
        }
        if let Some(base) = cast {
            let child = format!("{path}.function.argument");
            if !apps
                .iter()
                .any(|a| a["path"] == child && a["constant"] == base)
            {
                return None;
            }
        }
        Some(path)
    })
}

// In a proof by contradiction the function itself is a local hypothesis.
// Check the occurrence, not just the shared node id or the printed name.
fn local_site<'a>(
    summary: &'a Value,
    head: &str,
    used: &HashSet<String>,
    evidence: Option<&str>,
) -> Option<&'a str> {
    summary["applications"].as_array()?.iter().find_map(|app| {
        let path = app["path"].as_str()?;
        if !app["constant"].is_null()
            || app["head"] != app["function"]
            || claimed(path, used)
            || evidence.is_some_and(|prefix| !inside(prefix, app))
        {
            return None;
        }
        let function = format!("{path}.function");
        summary["uses"]
            .as_array()?
            .iter()
            .any(|usage| {
                usage["node"] == app["head"]
                    && usage["path"] == function
                    && usage["sourceName"] == head
            })
            .then_some(path)
    })
}

// A pair of projections can be read as one inference only when both
// applications are at the actual argument positions of the constructor.
fn directions(summary: &Value, path: &str, selected: &[&Value]) -> bool {
    let [first, second] = selected else {
        return false;
    };
    if first["binder"] != second["binder"] {
        return false;
    }
    let Some(apps) = summary["applications"].as_array() else {
        return false;
    };
    [
        ("function.argument", "Iff.mp", first),
        ("argument", "Iff.mpr", second),
    ]
    .iter()
    .all(|(suffix, name, usage)| {
        let child = format!("{path}.{suffix}");
        usage["path"] == format!("{child}.argument")
            && apps
                .iter()
                .any(|a| a["path"] == child && a["constant"] == *name)
    })
}

fn inside(path: &str, occurrence: &Value) -> bool {
    occurrence["path"]
        .as_str()
        .and_then(|p| p.strip_prefix(path))
        .is_some_and(|suffix| suffix.is_empty() || suffix.starts_with('.'))
}

// A local equality from a have step can be a let or the argument
// of a continuation. Its binder must enclose the selected application.
// The same name elsewhere in the proof cannot justify a substitution.
fn local_equality(summary: &Value, path: &str, usage: &Value) -> bool {
    summary["bindings"].as_array().is_some_and(|bindings| {
        bindings.iter().any(|b| {
            b["node"] == usage["binder"]
                && b["premise"] == false
                && b["domainHead"] == "Eq"
                && matches!(b["kind"].as_str(), Some("lambda" | "let"))
                && b["path"].as_str().is_some_and(|p| {
                    path.strip_prefix(p)
                        .is_some_and(|s| s == ".body" || s.starts_with(".body."))
                })
        })
    })
}

// A bare symmetry step searches the context in declaration order. Preserve
// the short form for the first equality but give other binders by name.
// The bvar must be the proof argument, not a use in the implicit type,
// either side of the equality, or another step of the same declaration.
fn named_symmetry(
    summary: &Value,
    path: &str,
    name: &str,
    premises: &[&Value],
    locals: &[&Value],
) -> bool {
    let operand = format!("{path}.argument");
    let Some(proof) = premises
        .iter()
        .chain(locals)
        .find(|p| p["path"] == operand && p["sourceName"] == name)
    else {
        return false;
    };
    if local_equality(summary, path, proof) {
        return true;
    }
    let first = summary["bindings"].as_array().and_then(|rows| {
        rows.iter()
            .find(|b| b["premise"] == true && b["domainHead"] == "Eq")
    });
    if first.is_some_and(|b| b["node"] != proof["binder"]) {
        return true;
    }
    // Keep the established reading for real scalar equalities.
    let ty = format!("{path}.function.function.function.argument");
    summary["constants"]
        .as_array()
        .is_some_and(|cs| cs.iter().any(|c| c["path"] == ty && c["name"] == "Real"))
}

pub(crate) fn choose(
    summary: &Value,
    step: &Value,
    index: usize,
    original: &str,
    used: &mut HashSet<String>,
) -> Value {
    let explicit = original.strip_prefix("Lean ");
    let words = explicit
        .unwrap_or(original)
        .split_whitespace()
        .collect::<Vec<_>>();
    let first = words.first().copied().unwrap_or_default();
    let head = match first {
        _ if words.len() == 1 => first,
        "conjunction" => "And.intro",
        "first" => "And.left",
        "second" => "And.right",
        "forward" => "Iff.mp",
        "backward" => "Iff.mpr",
        "falsity" => "False.elim",
        "substitution" if words.get(1) == Some(&"using") => "Eq.mpr",
        _ => crate::mir::scalar::head(original).unwrap_or(first),
    };
    let bindings = summary["bindings"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let evidence = bindings.iter().find_map(|b| {
        let fact = b.get("fact")?;
        (fact["step"] == index).then_some(fact["valuePath"].as_str()?)
    });
    let named_fact = bindings
        .iter()
        .any(|b| b.get("fact").is_some() && b["sourceName"] == head);
    let application = site(summary, head, used, evidence).or_else(|| {
        if explicit.is_some() && words.len() == 2 {
            return local_site(summary, head, used, evidence);
        }
        None
    });
    let path = application.or_else(|| {
        for group in ["uses", "constants"] {
            for row in summary[group].as_array()? {
                let path = row["path"].as_str()?;
                let name = row.get("sourceName").unwrap_or(&row["name"]);
                if name == head
                    && !claimed(path, used)
                    && evidence.is_none_or(|prefix| inside(prefix, row))
                    && (!named_fact || row["factStep"].as_u64().is_some_and(|s| s < index as u64))
                {
                    return Some(path);
                }
            }
        }
        None
    });
    if let Some(p) = path {
        used.insert(p.to_owned());
    }
    let selected: Vec<_> = summary["premises"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|p| path.is_some_and(|prefix| inside(prefix, p)))
        .collect();
    let branch_names = summary["branchNames"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let substitution = matches!(words.as_slice(), ["substitution", "using", _, ..]);
    let locals: Vec<_> = summary["uses"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|p| {
            path.is_some_and(|prefix| {
                inside(prefix, p)
                    && (branch_names.contains(&p["sourceName"])
                        || p["factStep"].as_u64().is_some_and(|s| s < index as u64)
                        || (substitution
                            && p["sourceName"] == words[2]
                            && local_equality(summary, prefix, p)))
            })
        })
        .collect();
    // Only a bvar resolving to that specific header binder can account
    // for an explicit premise. Equal types or labels alone are insufficient.
    let bound = bindings.iter().all(|b| {
        b["premise"] != true
            || !words.iter().any(|w| b["sourceName"] == *w)
            || selected.iter().any(|p| p["binder"] == b["node"])
    }) && branch_names.iter().all(|name| {
        !words.iter().any(|word| name == *word) || locals.iter().any(|p| p["sourceName"] == *name)
    }) && (!substitution
        || selected
            .iter()
            .chain(&locals)
            .filter(|p| p["sourceName"] == words[2])
            .count()
            == 1);
    let mut fallback = None;
    let mut candidate = original.to_owned();
    if explicit.is_some() && application.is_none() {
        fallback = Some("reading.no_application");
    } else if !bound {
        fallback = Some("reading.premise");
    } else if path.is_none() {
        fallback = Some("reading.no_application");
    } else if explicit.is_some() {
        if head == "le_abs_self" && words.len() == 2 {
            candidate = "absolute value bound".into();
        } else if head == "abs_le_of_sq_le_sq"
            && words.len() == 3
            && selected.len() == 2
            && selected[0]["sourceName"] == words[1]
            && selected[1]["sourceName"] == words[2]
        {
            candidate = format!("comparison of squares {} {}", words[1], words[2]);
        } else if head == "And.intro"
            && application.is_some_and(|p| directions(summary, p, &selected))
        {
            candidate = "automatic reasoning".into();
        } else if words.len() == 2
            && selected.len() == 2
            && selected[0]["sourceName"] == head
            && selected[1]["sourceName"] == words[1]
            && summary["bindings"].as_array().is_some_and(|rows| {
                rows.iter()
                    .any(|b| b["node"] == selected[0]["binder"] && b["domainHead"] == "Not")
            })
        {
            candidate = format!("contradiction {head} {}", words[1]);
        } else if head == "Eq.symm" && words.iter().skip(1).any(|w| *w == "Eq.symm") {
            fallback = Some("reading.nested_application");
        } else if head == "Eq.symm"
            && words.len() == 2
            && application
                .is_some_and(|path| named_symmetry(summary, path, words[1], &selected, &locals))
        {
            candidate = format!("reversing equality {}", words[1]);
        } else if head == "Eq.trans"
            && selected.is_empty()
            && summary["applications"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|app| {
                    application.is_some_and(|prefix| inside(prefix, app))
                        && app["constant"].as_str().is_some_and(|name| {
                            derive::identity(name.strip_prefix("MulZeroClass.").unwrap_or(name))
                        })
                })
        {
            // A composition of algebraic identities can normalize both
            // endpoints without a local intermediate equality. The exact
            // sequence of identities still has to agree during replay.
            candidate = "algebraic normalization".into();
        } else if let Some(method) = derive::phrase(head) {
            candidate = method.to_owned();
        } else {
            fallback = Some("reading.no_method");
        }
    }
    json!({"declaration":summary["name"],"step":index,"form":step["kind"],"span":step["span"],
        "original":original,"candidate":candidate,"path":path,"premises":selected,"locals":locals,
        "class":match (fallback, explicit) {
            (None, _) => "natural",
            (Some(_), Some(_)) => "structured",
            (Some(_), None) => "unsupported",
        },"fallback":fallback})
}

// A nested library proof is itself an application, even with no
// arguments. Bare argument names in Lath are scoped local references.
pub(crate) fn explicit_reason(original: String) -> String {
    if !original.starts_with("Lean ") {
        return original;
    }
    let words: Vec<_> = original.split_whitespace().collect();
    let mut result = Vec::new();
    for (i, word) in words.iter().copied().enumerate() {
        if i > 1 && matches!(word, "rfl" | "zero_le_one" | "zero_lt_one") && words[i - 1] != "(" {
            result.extend(["(", word, ")"]);
        } else {
            result.push(word);
        }
    }
    result.join(" ")
}

pub(super) fn render_explicit(
    manuscript: &super::surface::Manuscript<'_>,
) -> Result<String, usize> {
    manuscript
        .render_with(|_, _, original| explicit_reason(original))
        .map(|parts| parts.join("\n"))
}

#[cfg(test)]
pub(crate) fn explicit_fixture(input: &Value) -> Option<String> {
    render_explicit(&super::surface::Manuscript::read(input)?).ok()
}

pub(super) fn propose(
    manuscript: &super::surface::Manuscript<'_>,
    levels: &Value,
    reading: &mut Value,
) -> Result<(String, Option<Alternative>), usize> {
    let mut decisions = Vec::new();
    let mut declaration = None;
    let mut used = HashSet::new();
    let proposed = manuscript.render_with(|i, j, original| {
        if declaration != Some(i) {
            used.clear();
            declaration = Some(i);
            // The major premise of the split is not either branch's proof.
            if levels["declarations"][i]["layout"]["steps"]
                .as_array()
                .is_some_and(|steps| steps.iter().any(|s| s["kind"] == "rcases"))
            {
                if let Some(path) = site(&reading["declarations"][i], "lt_or_eq_of_le", &used, None)
                {
                    used.insert(path.to_owned());
                }
            }
        }
        let step = &levels["declarations"][i]["layout"]["steps"][j];
        let decision = choose(&reading["declarations"][i], step, j, &original, &mut used);
        let mut candidate = decision["candidate"].as_str().unwrap().to_owned();
        if decision["class"] == "structured" {
            candidate = explicit_reason(candidate);
        }
        decisions.push(decision);
        candidate
    })?;
    let text = proposed.join("\n");
    let retry = if decisions.iter().any(|d| d["original"] != d["candidate"]) {
        Some(Alternative {
            proposed,
            explicit: manuscript.render_with(|_, _, original| explicit_reason(original))?,
        })
    } else {
        None
    };
    reading["decisions"] = Value::Array(decisions);
    Ok((text, retry))
}

// Keep declaration boundaries supplied by the renderer. There is at most
// one retry, and it must verify the complete manuscript in its original order.
pub(super) struct Alternative {
    proposed: Vec<String>,
    explicit: Vec<String>,
}

impl Alternative {
    pub(super) fn retry(
        self,
        original: &Reply,
        checked: Option<&Reply>,
        reading: &mut Value,
        problem: Value,
    ) -> String {
        let code = problem["cause"][0]["code"]
            .as_str()
            .or_else(|| problem["code"].as_str())
            .unwrap_or("conversion.replay");
        let mut parts = self.explicit;
        let mut preserved = HashSet::new();
        // If the attempt yielded no checked Core or the mismatch cannot be
        // attributed to a declaration, fall back to the entire explicit form.
        if let Some(attempt) = checked.filter(|_| problem["section"] == "declarations") {
            let targets = &original.result()["declarations"];
            let actual = &attempt.result()["declarations"];
            for (i, part) in parts.iter_mut().enumerate() {
                if crate::core_compare::replay(&targets[i], &actual[i], false).is_ok() {
                    *part = self.proposed[i].clone();
                    preserved.insert(targets[i]["name"].as_str().unwrap());
                }
            }
        }
        reading["fallback"] = json!(code);
        for d in reading["decisions"].as_array_mut().unwrap() {
            if d["original"] != d["candidate"]
                && !preserved.contains(d["declaration"].as_str().unwrap())
            {
                d["class"] = json!("structured");
                d["fallback"] = json!(code);
            }
        }
        reading["failure"] = problem;
        parts.join("\n")
    }
}
