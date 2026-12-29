//! Source edits for direct, fully instantiated Mathlib applications.
//! No text in a selection is interpolated into either language.

use super::{compile, recover};
use crate::{settings::sha256, Error};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, Error>;

fn mismatch() -> Error {
    Error::new(
        0,
        "library.citation: missing or inconsistent local evidence",
    )
}

fn array(value: &Value) -> Result<&Vec<Value>> {
    value.as_array().ok_or_else(mismatch)
}

fn name(value: &Value) -> Result<&str> {
    value.as_str().ok_or_else(mismatch)
}

fn position(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(mismatch)
}

fn aliases(report: &Value) -> Result<BTreeMap<String, String>> {
    let mut taken: BTreeSet<_> = array(&report["mir"]["tokens"])?
        .iter()
        .filter_map(|t| t["text"].as_str().map(str::to_owned))
        .collect();
    let mut result = BTreeMap::new();
    for entry in array(&report["index"])? {
        let path = name(&entry["name"])?;
        let base = path.rsplit('.').next().ok_or_else(mismatch)?;
        let mut alias = base.to_owned();
        let mut i = 0;
        while !taken.insert(alias.clone()) {
            i += 1;
            alias = format!("{base}{i}");
        }
        result.insert(path.to_owned(), alias);
    }
    Ok(result)
}

fn plan(row: &Value, goal: &Value, item: &Value, alias: &str) -> Result<Option<Value>> {
    if row["metaChecked"] != true || !array(&row["remaining"])?.is_empty() {
        return Ok(None);
    }
    let args = array(&row["arguments"])?;
    let slots = array(&item["binders"])?;
    if slots.len() != args.len() {
        return Err(mismatch());
    }
    let mut terms = Vec::new();
    let mut origins = Vec::new();
    let mut locals = Vec::new();
    for (arg, slot) in args.iter().zip(slots) {
        if arg["local"].is_null() {
            return Ok(None);
        }
        let local = array(&goal["context"])?
            .get(position(&arg["local"])?)
            .ok_or_else(mismatch)?;
        if local["binder"].is_null() || local["name"].is_null() {
            return Ok(None);
        }
        if slot["kind"] == "instance" && local["kind"] != "instance" {
            return Ok(None);
        }
        if slot["kind"] == "explicit" {
            terms.push(name(&local["name"])?);
        }
        origins.push(&local["binder"]);
        locals.push(&arg["local"]);
    }
    let reason = format!("{alias}({})", terms.join(", "));
    Ok(Some(
        json!({"alias":alias,"reason":reason,"binders":origins,
        "application":{"name":goal["name"],"citation":row["name"],
                       "universes":row["universes"],"locals":locals}}),
    ))
}

/// Offer only direct applications whose implicit operands and premises all
/// have source binders. A partial result remains visible without an edit.
pub(super) fn offer(report: &mut Value) -> Result<()> {
    let aliases = aliases(report)?;
    let scope = json!([
        report["mir"]["revision"],
        report["environment"],
        report["budget"]
    ]);
    let index = report["index"].take();
    for goal in report["goals"].as_array_mut().ok_or_else(mismatch)? {
        let mut rows = goal["candidates"].take();
        for row in rows.as_array_mut().ok_or_else(mismatch)? {
            let item = array(&index)?
                .iter()
                .find(|i| i["name"] == row["name"])
                .ok_or_else(mismatch)?;
            let alias = aliases.get(name(&row["name"])?).ok_or_else(mismatch)?;
            let Some(mut edit) = plan(row, goal, item, alias)? else {
                continue;
            };
            let key = json!([scope, goal["hole"], item, row, edit]);
            edit["id"] = json!(sha256(key.to_string().as_bytes()));
            row["offer"] = edit;
        }
        goal["candidates"] = rows;
    }
    report["index"] = index;
    Ok(())
}

fn recover_source(out: &Value, mir: &Value) -> Result<String> {
    let mut aliases = BTreeMap::new();
    let mut roles = Vec::new();
    for node in array(&mir["nodes"])? {
        if let Some(published) = node.get("published") {
            aliases.insert(name(&node["name"])?, name(&published["local"])?);
        }
        if node["kind"] == "binder" && matches!(node["role"].as_str(), Some("assume" | "let")) {
            roles.push(&node["role"]);
        }
    }
    let request =
        json!({"module":out["module"],"code":out["code"],"aliases":aliases,"roles":roles});
    let result = recover(&request.to_string())?;
    if result["emission"]["code"] != out["code"] {
        return Err(mismatch());
    }
    Ok(name(&result["source"])?.to_owned())
}

/// Fresh lookup fixes every byte of every proposed edit. Work backwards
/// from the holes so that all byte offsets refer to the original revision.
pub(super) fn insert(source: &str, report: &Value, choices: &[String]) -> Result<Value> {
    let goals = array(&report["goals"])?;
    let mut selected: BTreeSet<_> = choices.iter().map(String::as_str).collect();
    if choices.len() != goals.len() || selected.len() != goals.len() {
        return Err(Error::new(
            0,
            "library.selection: expected one choice per query",
        ));
    }
    let mir = &report["mir"];
    let nodes = array(&mir["nodes"])?;
    let first = array(&mir["syntax"])?
        .iter()
        .find(|n| n["kind"] == "libraryClaim")
        .ok_or_else(mismatch)?;
    let start = position(&first["span"][0])?;
    let before = source.get(..start).ok_or_else(mismatch)?;
    let at = before.rfind('\n').map_or(0, |p| p + 1);
    let newline = if before[..at].ends_with("\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let mut uses = String::new();
    let mut paths = BTreeSet::new();
    let mut edits = Vec::new();
    let mut applied = Vec::new();
    for goal in goals {
        let row = array(&goal["candidates"])?
            .iter()
            .find(|row| {
                row["offer"]["id"]
                    .as_str()
                    .is_some_and(|id| selected.contains(id))
            })
            .ok_or_else(|| {
                Error::new(
                    0,
                    "library.selection: no current complete match for this hole",
                )
            })?;
        let edit = &row["offer"];
        selected.remove(name(&edit["id"])?);
        let hole = nodes
            .iter()
            .find(|n| n["id"] == goal["hole"])
            .ok_or_else(mismatch)?;
        let path = name(&row["name"])?;
        if paths.insert(path) {
            let alias = name(&edit["alias"])?;
            uses.push_str(&format!("use {path} as {alias}{newline}"));
        }
        let a = position(&hole["span"][0])?;
        let b = position(&hole["span"][1])?;
        edits.push((a, b, name(&edit["reason"])?));
        applied.push(edit);
    }
    let mut updated = source.to_owned();
    let mut end = source.len();
    for (a, b, reason) in edits.into_iter().rev() {
        if a < at || b > end || !source.get(a..b).is_some_and(|s| s.starts_with('?')) {
            return Err(mismatch());
        }
        updated.replace_range(a..b, reason);
        end = a;
    }
    updated.insert_str(at, &uses);
    let mut result = compile(&updated)?;
    if result["complete"] != true {
        return Err(mismatch());
    }
    let recovered = recover_source(&result["emission"], &result["mir"])?;
    result["format"] = json!("lath.library-cite");
    result["version"] = json!(1);
    result["baseRevision"] = mir["revision"].clone();
    result["environment"] = report["environment"].clone();
    result["source"] = json!(updated);
    result["recovered"] = json!(recovered);
    result["applied"] = json!(applied);
    Ok(result)
}

pub(super) fn check(applied: &Value, replay: &Value) -> Result<()> {
    let expected: Vec<_> = array(applied)?.iter().map(|v| &v["application"]).collect();
    if json!(expected) != *replay {
        return Err(mismatch());
    }
    Ok(())
}
