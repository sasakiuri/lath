//! Quick fixes offer a bounded, local menu. Only a fresh proof-service
//! replay of the chosen entry can produce a reviewed buffer edit.
use super::{
    super::{actions::prove, choices, diagnostics, select, Call},
    jobs::{Answer, MODIFIED},
    text::Document,
    version, INVALID,
};
use crate::{completion, parser};
use serde_json::{json, Value};

type Error = (i32, &'static str);
const BAD: Error = (INVALID, "Invalid proof action");
const FAILED: Error = (-32803, "The selected reason did not pass replay");
const MAX_BYTES: usize = 64 * 1024;

pub(super) fn request(doc: &Document, params: &Value) -> Result<Option<[usize; 2]>, Error> {
    let range = &params["range"];
    let position = |key: &str| {
        doc.lines
            .offset(&doc.source, &range[key])
            .ok_or((INVALID, "Invalid UTF-16 range"))
    };
    let (start, end) = (position("start")?, position("end")?);
    if start > end {
        return Err((INVALID, "Reversed code action range"));
    }
    if let Some(only) = params["context"].get("only") {
        let kinds = only.as_array().ok_or(BAD)?;
        if kinds.iter().any(|kind| !kind.is_string()) {
            return Err(BAD);
        }
        if !kinds.iter().any(|kind| kind == "quickfix" || kind == "") {
            return Ok(None);
        }
    }
    Ok(Some([start, end]))
}

pub(super) fn validate(doc: &Document, action: &Value) -> Result<(), Error> {
    let data = &action["data"];
    if version(&data["textDocument"]) != Some(doc.version)
        || data["generation"] != doc.generation
        || data["revision"] != doc.revision
        || data["snapshot"] != doc.snapshot
    {
        return Err(MODIFIED);
    }
    if action["kind"] != "quickfix"
        || !action["title"].is_string()
        || action.get("edit").is_some()
        || action.get("command").is_some()
        || !data["declaration"].is_string()
        || !data["step"].is_string()
        || !data["candidateId"]
            .as_str()
            .is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
        || serde_json::to_vec(action).map_err(|_| BAD)?.len() > MAX_BYTES
    {
        return Err(BAD);
    }
    Ok(())
}

fn action(doc: &Document, search: &Value, row: &Value, diff: &Value) -> Option<Value> {
    let span @ [start, end] = select::span(&diff["span"])?;
    let old = doc.source.get(start..end)?;
    let new = diff["after"].as_str()?;
    if !old.starts_with('?')
        || old != search["reason"]
        || old != diff["before"]
        || old == new
        || new.contains(['\n', '\r'])
        || diff["class"] != "review"
        || search["origin"] != diff["span"]
    {
        return None;
    }
    Some(json!({
        "title":format!("Replace {old} with {new}"), "kind":"quickfix",
        "data":{
            "textDocument":{"uri":doc.uri,"version":doc.version},
            "generation":doc.generation,"revision":doc.revision,"snapshot":doc.snapshot,
            "declaration":search["declaration"],"step":search["step"],
            "candidateId":row["candidateId"],"range":doc.range(span)?
        }
    }))
}

pub(super) fn list(doc: &Document, [start, end]: [usize; 2], call: &mut Call) -> Answer {
    if !parser::parse(&doc.source, "document").is_ok_and(|t| t.complete) {
        return Ok(json!([]));
    }
    let mut report = completion::inspect(&doc.source, &doc.unit, doc.budget);
    diagnostics::locate(&mut report, &doc.source);
    let mut result = Vec::new();
    let mut searches = 0;
    for (decl, ordinal, entry) in select::numbered_holes(&report) {
        let Some([a, b]) = select::span(&entry["origin"]) else {
            continue;
        };
        let hit = if start == end {
            a <= start && start <= b
        } else {
            start < b && a < end
        };
        if !hit || !entry["name"].as_str().is_some_and(|n| n.starts_with('?')) {
            continue;
        }
        if searches == 8 {
            break;
        }
        searches += 1;
        let Ok(mut search) = select::select(
            &doc.source,
            &doc.unit,
            &report,
            decl,
            &format!("s{ordinal}"),
            true,
            doc.budget,
        ) else {
            continue;
        };
        if search["reasonId"] != entry["reason"]
            || choices::attach(call, &report, &mut search).is_err()
        {
            continue;
        }
        for row in select::items(&search["candidates"]) {
            if !choices::complete(row) {
                continue;
            }
            call.candidate_id = row["candidateId"].as_str().map(str::to_owned);
            if let Some(option) = prove::proposal(call, &report, &search, row)
                .and_then(|diff| action(doc, &search, row, &diff))
                .filter(|item| validate(doc, item).is_ok())
            {
                result.push(option);
                if result.len() == 32 {
                    return Ok(Value::Array(result));
                }
            }
        }
    }
    Ok(Value::Array(result))
}

pub(super) fn resolve(doc: &Document, call: &Call, requested: &Value, reply: &Value) -> Answer {
    let report = &reply["result"];
    let checked = reply["exitCode"] == 0 && report["verified"] == true;
    let draft =
        reply["exitCode"] == 1 && report["state"] == "incomplete" && report["verified"] == false;
    if !reply["error"].is_null() || !(checked || draft) || !prove::replayed(call, report) {
        return Err(FAILED);
    }
    // Rebuild the title, selector, range and replacement from the actual
    // receipt. Never return client-supplied edits or a command.
    let diff = &report["diff"];
    let mut result = action(doc, &report["search"], &report["candidate"], diff).ok_or(FAILED)?;
    if result != *requested {
        return Err(BAD);
    }
    result["edit"] = json!({"documentChanges":[{
        "textDocument":result["data"]["textDocument"],
        "edits":[{"range":result["data"]["range"],"newText":diff["after"]}]
    }]});
    Ok(result)
}
