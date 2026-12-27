//! Compile a complete standalone manuscript. Public entry points accept
//! source bytes only. A candidate cannot replace its own expected task.

mod blocks;
pub(crate) mod emit;
mod reasons;

use crate::{correspondence::Frozen, mir, settings::sha256, worker::Worker, Error};
use serde_json::{json, Value};

fn malformed() -> Error {
    Error::new(0, "malformed or incomplete resolved proof")
}

fn node<'a>(r: &'a Value, id: &str) -> Result<&'a Value, Error> {
    let key = if id == "syntax" || id.starts_with("syntax/") {
        "syntax"
    } else {
        "nodes"
    };
    r["mir"][key]
        .as_array()
        .ok_or_else(malformed)?
        .iter()
        .find(|n| n["id"] == id)
        .ok_or_else(malformed)
}

fn targets<'a>(r: &'a Value, id: &str, role: &str) -> Result<Vec<&'a str>, Error> {
    r["mir"]["edges"]
        .as_array()
        .ok_or_else(malformed)?
        .iter()
        .filter(|e| e["from"] == id && e["role"] == role)
        .map(|e| e["to"].as_str().ok_or_else(malformed))
        .collect()
}

fn one<'a>(r: &'a Value, id: &str, role: &str) -> Result<&'a str, Error> {
    match targets(r, id, role)?.as_slice() {
        [target] => Ok(*target),
        _ => Err(malformed()),
    }
}

fn quote(name: &str) -> Result<String, Error> {
    crate::target_mir::name(&json!({"name":name})).map(|s| format!("«{s}»"))
}

fn fail(mut record: Value, state: &str, issues: Value) -> Value {
    record["state"] = json!(state);
    record["diagnostics"] = issues;
    record["verified"] = json!(false);
    record
}

fn error(record: Value, cause: Error) -> Value {
    let code = if cause.message.starts_with("explicit.search") {
        "proof.search_required"
    } else {
        "explicit.unsupported"
    };
    fail(
        record,
        "incomplete",
        json!([{"code":code,"offset":cause.offset,"message":cause.message}]),
    )
}

fn prepare(source: &str, unit: &str) -> Value {
    let mut record = json!({
        "version":1, "revision":sha256(source.as_bytes()), "unit":unit,
        "state":"pending","verified":false,"diagnostics":[],"resolution":null,
        "emission":null,"baseline":null,"first":null,"second":null,"audit":null
    });
    let resolution = match mir::resolve(source, unit) {
        Ok(value) => value,
        Err(e) => {
            return fail(
                record,
                "rejected",
                json!([{"code":"explicit.source","offset":e.offset,"message":e.message}]),
            )
        }
    };
    record["resolution"] = resolution;
    let resolution = &record["resolution"];
    let mut issues = resolution["diagnostics"].clone();
    let Some(list) = issues.as_array_mut() else {
        return error(record, malformed());
    };
    let mut rejected = list.iter().any(|issue| {
        !matches!(
            issue["code"].as_str(),
            Some(
                "proof.hole"
                    | "proof.incomplete_dependency"
                    | "proof.unsupported"
                    | "proof.nonzero_required"
                    | "scope.limit"
            )
        )
    });
    for row in resolution["declarations"].as_array().into_iter().flatten() {
        match row["state"].as_str() {
            Some("pending") => continue,
            Some("conjecture") => list.push(json!({"code":"proof.conjecture","id":row["id"]})),
            Some("incomplete") => {}
            _ => rejected = true,
        }
    }
    if rejected || !list.is_empty() || resolution["complete"] != true {
        return fail(
            record,
            if rejected { "rejected" } else { "incomplete" },
            issues,
        );
    }
    record
}

/// Produce a candidate without starting Lean. No successful compile certifies
/// an obligation or writes a replacement to the caller's manuscript.
pub fn compile(source: &str, unit: &str) -> Value {
    compile_with(source, unit, emit::emit)
}

pub(crate) fn compile_with(
    source: &str,
    unit: &str,
    emit: impl FnOnce(&Value) -> Result<Value, Error>,
) -> Value {
    let mut record = prepare(source, unit);
    if record["state"] == "pending" {
        match emit(&record["resolution"]) {
            Ok(value) => record["emission"] = value,
            Err(e) => return error(record, e),
        }
    }
    record
}

fn identical(first: &Value, second: &Value) -> bool {
    let (Some(a), Some(b)) = (first.as_object(), second.as_object()) else {
        return false;
    };
    a.len() == b.len()
        && a.iter()
            .all(|(k, v)| k == "timingsNs" || b.get(k) == Some(v))
}

// Worker diagnostics use one-based lines and character columns. Translate
// them to UTF-8 offsets before looking for the most specific source range.
fn locate<'a>(emission: &'a Value, issue: &Value) -> Option<&'a Value> {
    let code = emission["code"].as_str()?;
    let line = usize::try_from(issue["line"].as_u64()?.checked_sub(1)?).ok()?;
    let column = usize::try_from(issue["column"].as_u64()?.checked_sub(1)?).ok()?;
    let mut lines = code.split_inclusive('\n');
    let start: usize = lines.by_ref().take(line).map(str::len).sum();
    let text = lines.next()?;
    let pos = start + text.char_indices().nth(column)?.0;
    emission["origins"]
        .as_array()?
        .iter()
        .filter_map(|entry| {
            let first = usize::try_from(entry["generated"][0].as_u64()?).ok()?;
            let last = usize::try_from(entry["generated"][1].as_u64()?).ok()?;
            (first <= pos && pos < last).then(|| (last - first, entry))
        })
        .min_by_key(|(size, _)| *size)
        .map(|(_, entry)| entry)
}

fn failure(mut record: Value, audit: Value) -> Value {
    let state = match audit["state"].as_str() {
        Some("incomplete") => "incomplete",
        Some("rejected") => "rejected",
        _ => "unavailable",
    };
    let mut issue = audit["cause"].clone();
    if matches!(issue["stage"].as_str(), Some("first" | "second")) {
        for diagnostic in issue["diagnostics"].as_array_mut().into_iter().flatten() {
            if let Some(entry) = locate(&record["emission"], diagnostic) {
                diagnostic["origin"] = entry["id"].clone();
                diagnostic["span"] = entry["source"].clone();
            }
        }
    }
    record["audit"] = audit;
    fail(record, state, json!([issue]))
}

/// Freeze independent targets before emission and submit the exact generated
/// program twice. Both runs replay the proof produced from this manuscript.
pub fn verify(worker: &mut Worker, source: &str, unit: &str) -> Value {
    verify_with(worker, source, unit, emit::emit)
}

pub(crate) fn verify_with(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    emit: impl FnOnce(&Value) -> Result<Value, Error>,
) -> Value {
    check(worker, source, unit, emit, &mut None, |_| Vec::new())
}

pub(crate) fn verify_live(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    checked: &mut Option<crate::worker::Reply>,
    unrepresented: fn(&Value) -> Vec<Value>,
) -> Value {
    check(worker, source, unit, emit::emit, checked, unrepresented)
}

pub(crate) fn check(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    emit: impl FnOnce(&Value) -> Result<Value, Error>,
    checked: &mut Option<crate::worker::Reply>,
    unrepresented: fn(&Value) -> Vec<Value>,
) -> Value {
    *checked = None;
    let mut record = prepare(source, unit);
    if record["state"] != "pending" {
        return record;
    }
    // A conversion must preserve manuscript items outside the mathematical
    // declaration inventory. Report them before emitting a partial program.
    let retained = unrepresented(&record["resolution"]["mir"]);
    if !retained.is_empty() {
        return fail(record, "retained", Value::Array(retained));
    }
    let frozen = match Frozen::capture_audited(worker, source, unit) {
        Ok(f) => f,
        Err(problem) => return failure(record, problem),
    };
    let emission = match emit(&record["resolution"]) {
        Ok(v) => v,
        Err(e) => return error(record, e),
    };
    let req = json!({"version":2,"method":"verify","params":{
        "code":emission["code"],"names":emission["names"],"closure":1
    }});
    record["emission"] = emission;
    let worker_error = |record, stage: &str, e: crate::worker::WorkerError| {
        fail(
            record,
            "unavailable",
            json!([{"stage":stage,"code":e.code,"message":e.message}]),
        )
    };
    let first = match worker.verify_generated(req.clone(), false) {
        Ok(reply) => reply,
        Err(e) => return worker_error(record, "first", e),
    };
    let second = match worker.verify_generated(req, false) {
        Ok(reply) => reply,
        Err(e) => {
            record["first"] = json!(first);
            return worker_error(record, "second", e);
        }
    };
    let audit = frozen.audit(source, unit, &first, &second);
    let same = first.request()["params"] == second.request()["params"]
        && identical(first.result(), second.result());
    record["baseline"] = json!(frozen);
    record["first"] = json!(first);
    record["second"] = json!(second);
    let result = match audit {
        Err(problem) => return failure(record, problem),
        Ok(value) => value,
    };
    record["audit"] = result;
    if !same || !first.precedes(&second) || record["audit"]["audited"] != true {
        return fail(
            record,
            "unavailable",
            json!([{"code":"explicit.replay_mismatch"}]),
        );
    }
    record["state"] = json!("verified");
    record["verified"] = json!(true);
    *checked = Some(first);
    record
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_source_identity_and_withholds_draft_status() {
        let text = "lemma keep\r\nlet x : ℕ\r\nshow x = x\r\nproof\r\nby reflexivity\r\nend\r\n";
        let candidate = compile(text, "Control");
        assert_eq!(candidate["revision"], sha256(text.as_bytes()));
        assert_eq!(
            candidate["state"], "pending",
            "{}",
            candidate["diagnostics"]
        );
        assert_eq!(candidate["verified"], false);
        for unfinished in ["?a", "sorry", "admit", "auto"] {
            let report = compile(&text.replace("reflexivity", unfinished), "Control");
            assert_eq!(report["state"], "incomplete", "{}", report["diagnostics"]);
            assert_eq!(report["verified"], false);
            assert!(report["emission"].is_null());
        }
    }

    #[test]
    fn kernel_locations_follow_unicode_and_smallest_owner() {
        let generated = "theorem x : True := by\n  exact «π» bad\n";
        let pos = generated.find("bad").unwrap();
        let emission = json!({"code":generated,"origins":[
            {"id":"outer","source":[0,43],"generated":[0,generated.len()]},
            {"id":"inner","source":[33,36],"generated":[pos,pos+3]}
        ]});
        assert_eq!(
            locate(&emission, &json!({"line":2,"column":13})).unwrap()["id"],
            "inner"
        );
        for issue in [
            json!({"line":0,"column":1}),
            json!({"line":9,"column":1}),
            json!({"line":2,"column":65}),
        ] {
            assert!(locate(&emission, &issue).is_none());
        }
    }

    #[test]
    fn clean_replay_requires_proof_and_dependencies() {
        let control = json!({"timingsNs":{},"status":"accepted","closure":["X"],"declarations":[{"bodyExpr":"h"}]});
        let mut candidate = control.clone();
        candidate["timingsNs"] = json!({"audit":40});
        assert!(identical(&control, &candidate));
        candidate["declarations"][0]["bodyExpr"] = json!("k");
        assert!(!identical(&control, &candidate));
        candidate = control.clone();
        candidate["closure"] = json!([]);
        assert!(!identical(&control, &candidate));
    }

    #[test]
    fn restricts_library_references_to_their_argument_positions() {
        let resolve = |term: &str| {
            mir::resolve(&format!("lemma t\nlet a, b : ℕ\nassume h : a = b\nshow a = b\nproof\nby Lean {term}\nend"),"Control").unwrap()
        };
        let nested = resolve("Eq.symm (Eq.symm h)");
        assert_eq!(nested["libraryUses"].as_array().unwrap().len(), 2);
        for rejected in [
            "Eq.symm le_refl",
            "congrArg h Add.add",
            "Add.add h",
            "Eq.trans h (unknown h)",
        ] {
            assert!(
                resolve(rejected)["diagnostics"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|x| x["code"] == "scope.unbound"),
                "{rejected}"
            );
        }
        let applied = resolve("add_comm 1 a");
        assert!(
            applied["diagnostics"].as_array().unwrap().is_empty(),
            "{}",
            applied["diagnostics"]
        );
        assert_eq!(
            applied["obligations"][0]["arguments"][0],
            json!(["number", "ℕ", "1"])
        );
    }

    #[test]
    fn rejects_unwritten_argument_casts() {
        let input="lemma reflexiveReal\nlet x : ℝ\nshow x = x\nproof\nby reflexivity\nend\nlemma trial\nlet n : ℕ\nshow (↑n : ℝ) = (↑n : ℝ)\nproof\nby Lean reflexiveReal n\nend";
        for arg in ["n", "(n)", "(n + 1)"] {
            let bad = compile(
                &input.replace("reflexiveReal n", &format!("reflexiveReal {arg}")),
                "Test",
            );
            assert_eq!(bad["state"], "rejected", "{arg} {}", bad["diagnostics"]);
            assert!(bad["diagnostics"]
                .as_array()
                .unwrap()
                .iter()
                .any(|d| d["code"] == "type.mismatch"));
        }
        let good = compile(
            &input.replace("reflexiveReal n", "reflexiveReal ((↑n : ℝ))"),
            "Test",
        );
        assert_eq!(good["state"], "pending", "{}", good["diagnostics"]);
    }
}
