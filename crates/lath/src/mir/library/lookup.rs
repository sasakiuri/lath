//! Offline lookup over the public, revision-pinned Mathlib subset.
//! A match is advice. It never discharges a Lath obligation.

use super::{failure, lower};
use crate::{
    package_environment::{self, Attestation},
    settings::sha256,
    worker::Worker,
    Error,
};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;

const ADAPTER: &[u8] = include_bytes!("../../../../../backends/lean/Library.lean");
const SOURCES: [(&str, &str, &str); 3] = [
    (
        "Mathlib.Logic.Basic",
        ".lake/packages/mathlib/Mathlib/Logic/Basic.lean",
        "47ef53e1724eb126d4ef38cdf14481087c52957efcc7cdd65bcc9eec75bfc918",
    ),
    (
        "Mathlib.Data.Set.Basic",
        ".lake/packages/mathlib/Mathlib/Data/Set/Basic.lean",
        "7ea2508e8de505d4afe889045ada2d1c4e3ac89558761a8a199d1d7dc00c1fa3",
    ),
    (
        "Mathlib.Algebra.Group.Basic",
        ".lake/packages/mathlib/Mathlib/Algebra/Group/Basic.lean",
        "ac1ba27b5b42b73553d6d234754032aa2b17bf3ee74018b25d2e746a79965616",
    ),
];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    source: String,
    mathlib: String,
    budget: u16,
}

fn bad_reply() -> Error {
    Error::new(0, "package.environment: inconsistent library lookup")
}

// Connect local indices by telescope order, including anonymous premises.
// A printed name alone cannot identify an assumption in the source.
fn origins(mir: &Value, goals: &mut [Value]) -> Result<(), Error> {
    let nodes = mir["nodes"].as_array().ok_or_else(bad_reply)?;
    let edges = mir["edges"].as_array().ok_or_else(bad_reply)?;
    let mut arguments: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut binders = BTreeMap::new();
    for edge in edges {
        let from = edge["from"].as_str().ok_or_else(bad_reply)?;
        if edge["role"] == "argument" {
            arguments
                .entry(from)
                .or_default()
                .push(edge["to"].as_str().ok_or_else(bad_reply)?);
        } else if edge["role"] == "binds" {
            binders.insert(from, &edge["to"]);
        }
    }
    let mut claims = nodes.iter().filter(|n| n["kind"] == "declaration");
    for goal in goals {
        let claim = claims.next().ok_or_else(bad_reply)?;
        let id = claim["id"].as_str().ok_or_else(bad_reply)?;
        let args = arguments.remove(id).unwrap_or_default();
        let locals = goal["context"].as_array_mut().ok_or_else(bad_reply)?;
        if args.len() != locals.len() {
            return Err(bad_reply());
        }
        for (local, arg) in locals.iter_mut().zip(args) {
            local["argument"] = json!(arg);
            local["binder"] = json!(binders.get(arg));
        }
        goal["declaration"] = claim["id"].clone();
        goal["name"] = claim["name"].clone();
        goal["hole"] = claim["hole"].clone();
        goal["origin"] = claim["goal"].clone();
    }
    if claims.next().is_some() {
        return Err(bad_reply());
    }
    Ok(())
}

/// Resolve only declarations from the pinned public index. The peer receives
/// generated propositions, never the manuscript or paths supplied by a caller.
pub fn search(input: &str) -> Result<Value, Error> {
    let req: Query = serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
    execute(req, None)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selection {
    query: Query,
    revision: String,
    choices: Vec<String>,
}

/// The request identifies previously offered edits. Resolve them again on
/// the same revision and replay the resulting code in a fresh environment.
pub fn cite(input: &str) -> Result<Value, Error> {
    let selection: Selection =
        serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
    if sha256(selection.query.source.as_bytes()) != selection.revision {
        return Err(Error::new(0, "library.revision: changed source"));
    }
    execute(selection.query, Some(selection.choices))
}

fn call(guard: &Attestation, request: Value) -> Result<Value, Error> {
    guard.check()?;
    let answer = Worker::library_query(guard, request);
    guard.check()?;
    answer.map_err(|e| {
        Error::new(
            0,
            format!("package.environment: lookup {} {}", e.code, e.message),
        )
    })
}

fn execute(req: Query, choices: Option<Vec<String>>) -> Result<Value, Error> {
    let pins = package_environment::pins()?;
    if pins["mathlib"]["commit"] != req.mathlib {
        return Err(Error::new(
            0,
            "library.pin: expected the installed Mathlib revision",
        ));
    }
    if req.budget > 4096 || req.source.len() > 65536 {
        return Err(Error::new(0, "library.limit: query size or work budget"));
    }
    let mut report = lower(&req.source, true)?;
    if report["complete"] != true {
        return Ok(report);
    }
    let out = report["emission"].take();
    let imports = out["imports"].as_array().ok_or_else(bad_reply)?;
    if imports
        .iter()
        .any(|m| !SOURCES.iter().any(|(name, ..)| m == name))
    {
        return Err(Error::new(
            0,
            "library.import: expected a pinned query module",
        ));
    }
    let count = out["names"].as_array().ok_or_else(bad_reply)?.len();
    if count > 32 {
        return Err(Error::new(0, "library.limit: at most 32 queries"));
    }

    let mut guard = Attestation::capture()?;
    guard.include("backends/lean/Library.lean", &sha256(ADAPTER))?;
    for (_, path, hash) in SOURCES {
        guard.include(path, hash)?;
    }
    let mut request = json!({"code":out["code"], "count":count, "budget":req.budget});
    let mut answer = call(&guard, request.clone())?;
    if let Some(reason) = answer["rejected"].as_str() {
        return Ok(failure(
            json!([{"code":"library.type","message":reason,"span":[0,req.source.len()]}]),
        ));
    }
    let mut visible = Vec::new();
    let index = answer["index"].as_array_mut().ok_or_else(bad_reply)?;
    if index.len() != 4 {
        return Err(bad_reply());
    }
    for item in index {
        let (_, path, digest) = SOURCES
            .iter()
            .find(|(module, ..)| item["module"] == *module)
            .ok_or_else(bad_reply)?;
        item["source"] = json!(path);
        item["sha256"] = json!(digest);
        if imports.contains(&item["module"]) {
            visible.push(item["name"].clone());
        }
    }
    let goals = answer["goals"].as_array_mut().ok_or_else(bad_reply)?;
    origins(&report["mir"], goals)?;
    for goal in goals {
        goal["candidates"]
            .as_array_mut()
            .ok_or_else(bad_reply)?
            .retain(|row| visible.contains(&row["name"]));
    }
    report["format"] = json!("lath.library-search");
    report["version"] = json!(1);
    report["environment"] = json!({"mathlib":pins["mathlib"],"toolchain":pins["toolchain"],
        "imports":pins["imports"],"adapterSha256":sha256(ADAPTER)});
    report["imports"] = out["imports"].clone();
    report["budget"] = json!(req.budget);
    report["index"] = answer["index"].take();
    report["goals"] = answer["goals"].take();
    super::citation::offer(&mut report)?;
    let Some(choices) = choices else {
        return Ok(report);
    };
    let mut result = super::citation::insert(&req.source, &report, &choices)?;
    request["proof"] = result["emission"]["code"].clone();
    request["names"] = result["emission"]["names"].clone();
    let checked = call(&guard, request)?;
    if let Some(reason) = checked["rejected"].as_str() {
        return Ok(failure(
            json!([{"code":"library.replay","message":reason,"span":[0,req.source.len()]}]),
        ));
    }
    super::citation::check(&result["applied"], &checked["replayed"])?;
    result["replayed"] = checked["replayed"].clone();
    Ok(result)
}
