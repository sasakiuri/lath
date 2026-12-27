//! A second spelling of the compiler's freshly checked export. No external
//! Lean text enters this path. The normal importer must admit the spelling
//! independently, then the original and imported proof bodies must agree.

use crate::{
    settings::sha256,
    target_mir::{self, Body, Graph},
    Error,
};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};

fn invalid() -> Error {
    Error::new(0, "Unexpected standalone emission shape")
}

// The separating comma is outside the premise groups. A premise may itself
// contain a quantified expression with commas.
fn parameters(body: &str) -> Option<(&str, &str)> {
    let inner = body.strip_prefix("(∀ ")?.strip_suffix(')')?;
    let mut depth = 0_usize;
    for (i, c) in inner.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1)?,
            ',' if depth == 0 => return Some((&inner[..i], inner[i..].strip_prefix(", ")?)),
            _ => {}
        }
    }
    None
}

fn definition(command: &str) -> Option<String> {
    let (header, body) = command.split_once(" := ")?;
    if let Some(lambda) = body.strip_prefix("(fun ").and_then(|s| s.strip_suffix(')')) {
        let (name, ty) = header.split_once(" : ")?;
        let (domain, result) = ty.split_once(" → ")?;
        let (arg, value) = lambda.split_once(" => ")?;
        if !arg.ends_with(&format!(" : {domain})")) {
            return None;
        }
        Some(format!("{name} {arg} : {result} := {value}"))
    } else if let Some(lambda) = body
        .strip_prefix("(_root_.setOf (fun (")
        .and_then(|s| s.strip_suffix("))"))
    {
        let (arg, predicate) = lambda.split_once(") => ")?;
        let (name, _) = arg.split_once(" : ")?;
        Some(format!("{header} := {{{name} | {predicate}}}"))
    } else {
        Some(command.to_owned())
    }
}

fn statement<'a>(
    graph: &Graph<'a>,
    id: &'a str,
    name: &str,
    body: &str,
    command: &str,
) -> Result<String, Error> {
    let binders = graph.targets(id, "binds");
    if binders.is_empty() {
        return Ok(command.to_owned());
    }
    let mut prefix = format!(
        "theorem {} : {body} := by\n  intro",
        target_mir::quoted(name)
    );
    for binder in binders {
        let n = target_mir::name(graph.row(binder)?)?;
        prefix.push_str(&format!(" «{n}»"));
    }
    let proof = command
        .strip_prefix(&prefix)
        .filter(|s| s.starts_with('\n'))
        .ok_or_else(invalid)?;
    let (header, claim) = parameters(body).ok_or_else(invalid)?;
    let label = target_mir::quoted(name);
    Ok(format!("theorem {label} {header} : {claim} := by{proof}"))
}

// Quoted user names contain ASCII letters, digits and underscores only.
// A root qualification is removable only if no local name can shadow it.
fn spell(command: &str, names: &HashSet<&str>) -> Result<String, Error> {
    for (offset, prefix) in command.match_indices("_root_.") {
        let tail = &command[offset + prefix.len()..];
        let unqualified = tail.strip_prefix("MulZeroClass.").unwrap_or(tail);
        let name = unqualified
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .ok_or_else(invalid)?;
        if names.contains(name) {
            return Err(Error::new(
                0,
                "Removing a root qualification would shadow a library name",
            ));
        }
    }
    let mut bare = command
        .replace("_root_.MulZeroClass.", "")
        .replace("_root_.", "")
        .replace(" ^ (2 : ℕ)", " ^ 2");
    for name in names.iter().filter(|n| n.contains('.')) {
        // The closed importer checks the spelling of each unquoted component.
        bare = bare.replace(&target_mir::quoted(name), name);
    }
    Ok(bare
        .lines()
        .map(|line| {
            if let Some(before) = line
                .strip_suffix("exact Eq.refl _")
                .filter(|b| b.trim().is_empty())
            {
                format!("{before}rfl")
            } else if let Some(before) = line.strip_suffix(" := Eq.refl _") {
                format!("{before} := by rfl")
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n"))
}

pub(super) fn arrange(export: &Value) -> Result<Value, Error> {
    let emission = &export["emission"];
    let before = emission["code"].as_str().ok_or_else(invalid)?;
    for stage in ["first", "second"] {
        if export[stage]["request"]["params"]["code"] != before {
            return Err(invalid());
        }
    }
    let mir = &export["resolution"]["mir"];
    let graph = Graph::new(mir)?;
    let names = mir["nodes"]
        .as_array()
        .ok_or_else(invalid)?
        .iter()
        .filter(|r| matches!(r["kind"].as_str(), Some("binder" | "declaration")))
        .filter_map(|r| r["name"].as_str())
        .collect::<HashSet<_>>();
    let mapping = emission["origins"]
        .as_array()
        .ok_or_else(invalid)?
        .iter()
        .filter_map(|r| Some((r["id"].as_str()?, r)))
        .collect::<HashMap<_, _>>();
    let mut code = String::from("import Mathlib.Data.Real.Basic\n");
    let mut origins = vec![];
    for d in target_mir::declarations(&graph, mir)? {
        let row = mapping.get(d.id).ok_or_else(invalid)?;
        let [start, end]: [usize; 2] =
            serde_json::from_value(row["generated"].clone()).map_err(|_| invalid())?;
        let command = before.get(start..end).ok_or_else(invalid)?;
        let adjusted = match d.body {
            Body::Definition(body) if body == command => definition(command).ok_or_else(invalid)?,
            Body::Statement(body) => statement(&graph, d.id, d.name, &body, command)?,
            _ => return Err(invalid()),
        };
        code.push('\n');
        let from = code.len();
        code.push_str(&spell(&adjusted, &names)?);
        origins.push(json!({"id":d.id,"source":row["source"],"standalone":row["generated"],"generated":[from,code.len()]}));
        code.push('\n');
    }
    Ok(json!({"revision":sha256(code.as_bytes()),"code":code,"origins":origins}))
}
