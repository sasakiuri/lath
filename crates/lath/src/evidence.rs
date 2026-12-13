//! Structural checks for the pinned Lean worker protocol v2.
//! A well-formed result can still be a rejection. This module neither
//! elaborates expressions nor certifies that a declaration matches a task.

use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

type Check<T = ()> = Result<T, String>;
pub(super) const ALLOWED: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];
const INSTANCE: &str = "Lean.BinderInfo.instImplicit";

pub(super) fn require(ok: bool, message: &str) -> Check {
    if ok {
        Ok(())
    } else {
        Err(message.to_owned())
    }
}

pub(super) fn fields(value: &Value, keys: &[&str]) -> Check {
    require(
        value.as_object().is_some_and(|obj| {
            obj.len() == keys.len() && keys.iter().all(|k| obj.contains_key(*k))
        }),
        "missing or unexpected field",
    )
}

pub(super) fn array(value: &Value) -> Check<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "expected an array".into())
}

fn string(value: &Value) -> Check<&str> {
    value
        .as_str()
        .filter(|v| !v.contains('\0'))
        .ok_or_else(|| "invalid string".into())
}

pub(super) fn text(value: &Value) -> Check<&str> {
    let s = string(value)?;
    require(!s.trim().is_empty(), "blank text")?;
    Ok(s)
}

fn number(value: &Value) -> Check<u64> {
    value
        .as_u64()
        .ok_or_else(|| "expected an unsigned integer".into())
}

fn names(value: &Value) -> Check<Vec<&str>> {
    let mut seen = BTreeSet::new();
    array(value)?
        .iter()
        .map(|v| {
            let name = text(v)?;
            require(seen.insert(name), "duplicate name")?;
            Ok(name)
        })
        .collect()
}

fn imports(value: &Value) -> Check {
    require(
        names(value)? == ["Mathlib.Data.Real.Basic"],
        "unexpected Lean imports",
    )
}

fn timings(value: &Value, keys: &[&str]) -> Check {
    fields(value, keys)?;
    for key in keys {
        number(&value[*key])?;
    }
    Ok(())
}

pub(crate) fn validate_capabilities(result: &Value) -> Check {
    fields(
        result,
        &[
            "leanVersion",
            "trustLevel",
            "imports",
            "methods",
            "features",
            "timingsNs",
        ],
    )?;
    let version = include_str!("../../../lean-toolchain")
        .trim()
        .strip_prefix("leanprover/lean4:v")
        .ok_or("invalid Lean toolchain pin")?;
    let mut features = names(&result["features"])?;
    features.sort_unstable();
    require(
        result["leanVersion"] == version
            && number(&result["trustLevel"])? == 0
            && names(&result["methods"])? == ["capabilities", "verify"]
            && features
                == [
                    "bodyExpr",
                    "collectAxioms",
                    "expand",
                    "instances",
                    "search",
                    "typeExpr",
                ],
        "incompatible Lean worker",
    )?;
    imports(&result["imports"])?;
    timings(&result["timingsNs"], &["imports"])
}

fn selection<'a>(params: &'a Value, key: &str) -> Check<BTreeSet<&'a str>> {
    let Some(items) = params.get(key) else {
        return Ok(BTreeSet::new());
    };
    let items = array(items)?;
    let selected: BTreeSet<_> = items.iter().map(text).collect::<Check<_>>()?;
    require(
        key == "search" || items.len() == selected.len(),
        "duplicate expansion target",
    )?;
    Ok(selected)
}

fn budget(params: &Value) -> Check<u64> {
    params.get("budget").map_or(Ok(32), number)
}

pub(crate) fn validate_params(params: &Value) -> Check {
    let obj = params
        .as_object()
        .ok_or("expected verification parameters")?;
    require(
        obj.keys().all(|k| {
            matches!(
                k.as_str(),
                "code" | "names" | "expand" | "search" | "budget" | "closure"
            )
        }),
        "unknown verification parameter",
    )?;
    if let Some(version) = params.get("closure") {
        require(number(version)? == 1, "unsupported dependency closure")?;
    }
    text(&params["code"])?;
    let requested: BTreeSet<_> = names(&params["names"])?.into_iter().collect();
    require(
        !requested.is_empty()
            && budget(params)? <= 4096
            && selection(params, "expand")?.is_subset(&requested)
            && selection(params, "search")?.is_subset(&requested),
        "invalid declaration selection or search budget",
    )
}

fn level(value: &Value, parameters: &BTreeSet<&str>) -> Check {
    let mut pending = vec![value];
    while let Some(item) = pending.pop() {
        if item == "zero" {
            continue;
        }
        let object = item
            .as_object()
            .filter(|obj| obj.len() == 1)
            .ok_or("invalid universe level")?;
        for (key, arg) in object {
            match key.as_str() {
                "succ" => pending.push(arg),
                "max" | "imax" if array(arg)?.len() == 2 => pending.extend(array(arg)?),
                "param" if parameters.contains(text(arg)?) => (),
                _ => return Err("unresolved or malformed universe level".into()),
            }
        }
    }
    Ok(())
}

fn binder(node: &Value) -> Check<&str> {
    match text(&node["binderInfo"])? {
        b @ (INSTANCE
        | "Lean.BinderInfo.default"
        | "Lean.BinderInfo.implicit"
        | "Lean.BinderInfo.strictImplicit") => Ok(b),
        _ => Err("invalid Lean binder".into()),
    }
}

// Validate DAG edges in one pass. The minimum enclosing binder depth is
// propagated along every edge, even when the same node has several parents.
fn graph<'a>(
    value: &'a Value,
    instances: &Value,
    parameters: &BTreeSet<&str>,
    dependencies: &mut BTreeSet<&'a str>,
) -> Check {
    fields(value, &["nodes", "root"])?;
    let nodes = array(&value["nodes"])?;
    require(
        !nodes.is_empty() && number(&value["root"])? == (nodes.len() - 1) as u64,
        "invalid Core root",
    )?;
    let mut selected = array(instances)?.iter();
    let mut used = vec![false; nodes.len()];
    let mut depths = Vec::<u64>::with_capacity(nodes.len());
    for (index, node) in nodes.iter().enumerate() {
        let mut edge = |key: &str| -> Check<u64> {
            let i = usize::try_from(number(&node[key])?).map_err(|_| "oversize Core edge")?;
            let depth = depths.get(i).ok_or("forward or dangling Core edge")?;
            used[i] = true;
            Ok(*depth)
        };
        let depth = match text(&node["kind"])? {
            "bvar" => {
                fields(node, &["kind", "index"])?;
                number(&node["index"])?
                    .checked_add(1)
                    .ok_or("overflowing binder index")?
            }
            "sort" => {
                fields(node, &["kind", "level"])?;
                level(&node["level"], parameters)?;
                0
            }
            "const" => {
                fields(node, &["kind", "name", "levels"])?;
                dependencies.insert(text(&node["name"])?);
                for l in array(&node["levels"])? {
                    level(l, parameters)?;
                }
                0
            }
            "app" => {
                fields(node, &["kind", "function", "argument", "binderInfo"])?;
                if binder(node)? == INSTANCE {
                    require(
                        selected.next().and_then(Value::as_u64) == Some(index as u64),
                        "missing or misplaced instance",
                    )?;
                }
                edge("function")?.max(edge("argument")?)
            }
            "lambda" | "forall" => {
                fields(node, &["kind", "name", "domain", "body", "binderInfo"])?;
                string(&node["name"])?;
                binder(node)?;
                edge("domain")?.max(edge("body")?.saturating_sub(1))
            }
            "let" => {
                fields(
                    node,
                    &["kind", "name", "type", "value", "body", "nonDependent"],
                )?;
                string(&node["name"])?;
                require(node["nonDependent"].is_boolean(), "invalid let binder")?;
                edge("type")?
                    .max(edge("value")?)
                    .max(edge("body")?.saturating_sub(1))
            }
            "nat" => {
                fields(node, &["kind", "value"])?;
                let digits = text(&node["value"])?;
                require(
                    (digits == "0" || !digits.starts_with('0'))
                        && digits.bytes().all(|b| b.is_ascii_digit()),
                    "invalid natural literal",
                )?;
                0
            }
            "string" => {
                fields(node, &["kind", "value"])?;
                string(&node["value"])?;
                0
            }
            "proj" => {
                fields(node, &["kind", "name", "index", "structure"])?;
                text(&node["name"])?;
                number(&node["index"])?;
                edge("structure")?
            }
            _ => return Err("open or unknown Core node".into()),
        };
        depths.push(depth);
    }
    require(
        depths.last() == Some(&0)
            && used[..nodes.len() - 1].iter().all(|u| *u)
            && selected.next().is_none(),
        "open, unreachable or misindexed Core expression",
    )
}

struct Audit<'a> {
    dependencies: BTreeSet<&'a str>,
    axioms: BTreeSet<&'a str>,
}

fn declaration<'a>(entry: &'a Value, name: &str, auxiliary: bool) -> Check<Audit<'a>> {
    let mut keys = vec![
        "name",
        "kind",
        "type",
        "typeExpr",
        "bodyExpr",
        "imports",
        "instances",
        "dependencies",
        "levelParams",
        "axioms",
    ];
    if auxiliary {
        keys.push("owner");
    }
    fields(entry, &keys)?;
    require(
        entry["name"] == name
            && (entry["kind"] == "theorem" || (!auxiliary && entry["kind"] == "def")),
        "wrong declaration identity or kind",
    )?;
    text(&entry["type"])?;
    imports(&entry["imports"])?;
    fields(&entry["instances"], &["typeExpr", "bodyExpr"])?;
    let parameters = names(&entry["levelParams"])?.into_iter().collect();
    let mut dependencies = BTreeSet::new();
    for side in ["typeExpr", "bodyExpr"] {
        graph(
            &entry[side],
            &entry["instances"][side],
            &parameters,
            &mut dependencies,
        )?;
    }
    let axioms = names(&entry["axioms"])?;
    require(
        axioms.is_sorted()
            && !dependencies.contains("sorryAx")
            && dependencies
                .iter()
                .copied()
                .eq(names(&entry["dependencies"])?)
            && ALLOWED
                .iter()
                .all(|name| !dependencies.contains(name) || axioms.contains(name)),
        "incomplete dependency or axiom inventory",
    )?;
    Ok(Audit {
        dependencies,
        axioms: axioms.into_iter().collect(),
    })
}

#[cfg(target_os = "linux")]
pub(crate) fn validate_declaration(entry: &Value) -> Check {
    declaration(entry, text(&entry["name"])?, entry.get("owner").is_some()).map(|_| ())
}

fn audit(result: &Value, requested: &[&str]) -> Check {
    let declarations = array(&result["declarations"])?;
    let aux = names(&result["auxiliaries"])?;
    let proofs = array(&result["auxiliaryEvidence"])?;
    require(
        aux.is_sorted() && proofs.len() == aux.len() && declarations.len() == requested.len(),
        "invalid declaration count or auxiliary order",
    )?;
    fields(&result["axioms"], requested)?;
    fields(&result["unapproved"], requested)?;
    let mut owners = BTreeMap::new();
    for (&name, entry) in requested.iter().zip(declarations) {
        let row = declaration(entry, name, false)?;
        let extra: Vec<_> = row
            .axioms
            .iter()
            .copied()
            .filter(|a| !ALLOWED.contains(a))
            .collect();
        require(
            result["axioms"][name] == entry["axioms"]
                && names(&result["unapproved"][name])? == extra
                && (extra.is_empty() || result["status"] == "audit_failed"),
            "unapproved or inconsistent axiom evidence",
        )?;
        let prefix = format!("{name}._proof_");
        require(
            row.dependencies
                .iter()
                .all(|dep| !dep.starts_with(&prefix) || aux.binary_search(dep).is_ok()),
            "missing lifted proof",
        )?;
        owners.insert(name, row);
    }
    for (name, entry) in aux.into_iter().zip(proofs) {
        let row = declaration(entry, name, true)?;
        let owner = text(&entry["owner"])?;
        let parent = owners.get(owner).ok_or("unknown auxiliary owner")?;
        let suffix = name
            .strip_prefix(owner)
            .and_then(|s| s.strip_prefix("._proof_"))
            .ok_or("misnamed auxiliary")?;
        require(
            !suffix.is_empty()
                && suffix.bytes().all(|b| b.is_ascii_digit())
                && !owners.contains_key(name)
                && parent.dependencies.contains(name)
                && row.axioms.is_subset(&parent.axioms),
            "unaccounted auxiliary proof",
        )?;
    }
    Ok(())
}

fn search(record: &Value, name: &str, limit: u64) -> Check {
    fields(
        record,
        &[
            "declaration",
            "target",
            "budget",
            "work",
            "context",
            "candidates",
            "status",
        ],
    )?;
    let work = number(&record["work"])?;
    let candidates = array(&record["candidates"])?;
    let context = array(&record["context"])?;
    require(
        record["declaration"] == name
            && number(&record["budget"])? == limit
            && work <= limit
            && candidates.len() as u64 <= work,
        "invalid search accounting",
    )?;
    for local in context {
        fields(local, &["name", "type"])?;
        text(&local["name"])?;
        text(&local["type"])?;
    }
    let mut found = false;
    for hit in candidates {
        fields(
            hit,
            &[
                "lemma",
                "type",
                "remaining",
                "term",
                "metaChecked",
                "verified",
            ],
        )?;
        text(&hit["lemma"])?;
        text(&hit["type"])?;
        let remaining = array(&hit["remaining"])?;
        for premise in remaining {
            text(premise)?;
        }
        let complete = remaining.is_empty();
        require(
            hit["verified"] == false && hit["metaChecked"] == complete,
            "invalid search candidate verdict",
        )?;
        if complete {
            text(&hit["term"])?;
            found = true;
        } else {
            require(hit["term"].is_null(), "unexpected incomplete proof term")?;
        }
    }
    let status = text(&record["status"])?;
    if status == "not_theorem" {
        require(
            record["target"].is_null() && work == 0 && context.is_empty(),
            "invalid definition search",
        )
    } else {
        text(&record["target"])?;
        require(
            matches!(
                status,
                "found" | "budget_exhausted" | "partial" | "unresolved"
            ) && (status == "found") == found,
            "inconsistent search status",
        )
    }
}

pub(crate) fn validate_result(result: &Value, params: &Value) -> Check {
    validate_params(params)?;
    let status = text(&result["status"])?;
    let diagnostics = array(&result["diagnostics"])?;
    for issue in diagnostics {
        fields(issue, &["severity", "message", "line", "column"])?;
        text(&issue["message"])?;
        let severity = text(&issue["severity"])?;
        require(
            matches!(severity, "warning" | "information" | "error")
                && (severity != "error" || status != "accepted")
                && number(&issue["line"])? > 0
                && number(&issue["column"])? > 0,
            "invalid diagnostic",
        )?;
    }
    let clocks = ["audit", "elaboration", "search"];
    if result.get("axioms").is_none() {
        // A rejection before elaboration has no declaration evidence.
        require(
            matches!(status, "rejected" | "audit_failed") && !diagnostics.is_empty(),
            "missing audit or rejection diagnostic",
        )?;
        let mut keys = vec!["status", "diagnostics"];
        if let Some(times) = result.get("timingsNs") {
            timings(times, &clocks)?;
            keys.push("timingsNs");
        }
        if let Some(aux) = result.get("auxiliaries") {
            names(aux)?;
            keys.push("auxiliaries");
        }
        return fields(result, &keys);
    }
    let closure = params.get("closure").is_some();
    let mut keys = vec![
        "status",
        "diagnostics",
        "declarations",
        "auxiliaries",
        "auxiliaryEvidence",
        "timingsNs",
        "axioms",
        "unapproved",
        "expansions",
        "search",
    ];
    if closure {
        keys.push("closure");
    }
    fields(result, &keys)?;
    require(
        matches!(status, "accepted" | "audit_failed"),
        "unknown audit status",
    )?;
    timings(&result["timingsNs"], &clocks)?;
    audit(result, &names(&params["names"])?)?;
    if closure {
        crate::closure::validate(result)?;
    }
    for (key, param) in [("expansions", "expand"), ("search", "search")] {
        let selected = selection(params, param)?;
        fields(&result[key], &selected.iter().copied().collect::<Vec<_>>())?;
        for name in selected {
            let item = &result[key][name];
            if key == "expansions" {
                require(!text(item)?.contains('⋯'), "truncated expansion")?;
            } else {
                search(item, name, budget(params)?)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn request() -> Value {
        json!({"names": ["fresh"], "code": "import Mathlib.Data.Real.Basic\ntheorem fresh : True := True.intro\n"})
    }

    // Synthetic structural control. Only a live kernel check can establish a proof.
    fn report() -> Value {
        json!({
            "status": "accepted", "diagnostics": [], "auxiliaries": [], "auxiliaryEvidence": [],
            "timingsNs": {"elaboration":1, "audit":1, "search":1}, "expansions": {}, "search": {},
            "axioms": {"fresh":[]}, "unapproved":{"fresh":[]},
            "declarations": [{
                "name":"fresh", "kind":"theorem", "type":"True", "levelParams":[],
                "imports":["Mathlib.Data.Real.Basic"], "axioms":[], "dependencies":["True","True.intro"],
                "instances":{"typeExpr":[], "bodyExpr":[]},
                "typeExpr":{"root":0,"nodes":[{"kind":"const","name":"True","levels":[]}]},
                "bodyExpr":{"root":0,"nodes":[{"kind":"const","name":"True.intro","levels":[]}]}
            }]
        })
    }

    #[test]
    fn pins_capabilities_and_requests() {
        let mut hello = json!({
            "leanVersion":"4.19.0", "methods":["capabilities", "verify"], "imports":["Mathlib.Data.Real.Basic"],
            "trustLevel":0, "timingsNs":{"imports":1},
            "features":["collectAxioms","typeExpr","bodyExpr","instances","expand","search"]
        });
        validate_capabilities(&hello).unwrap();
        hello["trustLevel"] = json!(false);
        assert!(validate_capabilities(&hello).is_err());
        hello["trustLevel"] = json!(0);
        hello["features"][3] = json!("search");
        assert!(validate_capabilities(&hello).is_err());
        let mut params = request();
        params["search"] = json!(["fresh", "fresh"]);
        validate_params(&params).unwrap();
        for (field, value) in [
            ("code", json!("\0")),
            ("names", json!([])),
            ("names", json!(["fresh", "fresh"])),
            ("budget", json!(4097)),
            ("budget", json!(0.5)),
            ("expand", json!(["fresh", "fresh"])),
            ("search", json!(["missing"])),
            ("unknown", json!(null)),
        ] {
            let mut altered = params.clone();
            altered[field] = value;
            assert!(validate_params(&altered).is_err(), "{field}");
        }
    }

    #[test]
    fn rejects_partial_and_unauthorized_audits() {
        let params = request();
        let mut control = report();
        validate_result(&control, &params).unwrap();
        for path in ["", "/declarations/0", "/declarations/0/instances"] {
            for field in control.pointer(path).unwrap().as_object().unwrap().keys() {
                let mut bad = control.clone();
                bad.pointer_mut(path)
                    .unwrap()
                    .as_object_mut()
                    .unwrap()
                    .remove(field);
                assert!(validate_result(&bad, &params).is_err(), "{path}/{field}");
            }
        }
        for (path, value) in [
            ("/status", json!("verified")),
            ("/timingsNs/search", json!(false)),
            ("/declarations/0/name", json!("old")),
            ("/declarations/0/imports", json!(["Lean"])),
            ("/declarations/0/dependencies", json!(["True"])),
            ("/declarations/0/type", json!("T\0")),
            ("/axioms/fresh", json!(["propext"])),
            ("/unapproved/fresh", json!(["x"])),
            ("/expansions", json!({"fresh":"extra"})),
        ] {
            let mut bad = control.clone();
            *bad.pointer_mut(path).unwrap() = value;
            assert!(validate_result(&bad, &params).is_err(), "{path}");
        }
        control["declarations"][0]["axioms"] = json!(["extra"]);
        control["axioms"]["fresh"] = json!(["extra"]);
        control["unapproved"]["fresh"] = json!(["extra"]);
        assert!(validate_result(&control, &params).is_err());
        control["status"] = json!("audit_failed");
        validate_result(&control, &params).unwrap();
    }

    #[test]
    fn checks_closed_graphs_and_instances() {
        let mut expr = json!({"root":3,"nodes":[
            {"kind":"const","name":"C","levels":[{"max":["zero",{"param":"u"}]}]},
            {"kind":"bvar","index":0},
            {"kind":"app","function":0,"argument":1,"binderInfo":INSTANCE},
            {"kind":"lambda","domain":0,"name":"x","body":2,"binderInfo":"Lean.BinderInfo.default"}
        ]});
        let valid = |expr: &Value, indices: Value| {
            graph(expr, &indices, &BTreeSet::from(["u"]), &mut BTreeSet::new()).is_ok()
        };
        assert!(valid(&expr, json!([2])));
        for malformed in [json!([]), json!([1]), json!([2, 2]), json!([2.0])] {
            assert!(!valid(&expr, malformed));
        }
        for (path, value) in [
            ("/root", json!(2)),
            ("/nodes/0/levels", json!([{"param":"v"}])),
            ("/nodes/1/index", json!(u64::MAX)),
            ("/nodes/1/index", json!(1)),
            ("/nodes/1", json!({"kind":"mvar","id":"x"})),
            ("/nodes/2/function", json!(2)),
            ("/nodes/2/argument", json!(0)),
            ("/nodes/3/binderInfo", json!("unspecified")),
        ] {
            let mut bad = expr.clone();
            *bad.pointer_mut(path).unwrap() = value;
            assert!(!valid(&bad, json!([2])), "{path}");
        }
        // The bvar is bound through the body edge, but free through the domain.
        expr["nodes"][3]["domain"] = json!(1);
        assert!(!valid(&expr, json!([2])));
    }

    #[test]
    fn checks_auxiliary_ownership() {
        let name = "fresh._proof_1";
        let mut result = report();
        let mut proof = result["declarations"][0].clone();
        proof["name"] = json!(name);
        proof["owner"] = json!("fresh");
        result["declarations"][0]["bodyExpr"]["nodes"][0]["name"] = json!(name);
        result["declarations"][0]["dependencies"] = json!(["True", name]);
        assert!(validate_result(&result, &request()).is_err());
        result["auxiliaries"] = json!([name]);
        result["auxiliaryEvidence"] = json!([proof]);
        validate_result(&result, &request()).unwrap();
        for (key, val) in [
            ("owner", json!("other")),
            ("kind", json!("def")),
            ("axioms", json!(["propext"])),
        ] {
            let mut bad = result.clone();
            bad["auxiliaryEvidence"][0][key] = val;
            assert!(validate_result(&bad, &request()).is_err());
        }
    }

    #[test]
    fn checks_diagnostics_and_search() {
        let mut params = request();
        let diagnostic = json!({"severity":"error","line":1,"column":1,"message":"rejected"});
        let mut rejected = json!({"status":"rejected","diagnostics":[diagnostic]});
        validate_result(&rejected, &params).unwrap();
        rejected["diagnostics"][0]["column"] = json!(0);
        assert!(validate_result(&rejected, &params).is_err());
        let mut result = report();
        result["diagnostics"] = json!([diagnostic]);
        assert!(validate_result(&result, &params).is_err());
        result["diagnostics"] = json!([]);
        params["search"] = json!(["fresh"]);
        params["expand"] = json!(["fresh"]);
        result["expansions"]["fresh"] = json!("theorem fresh : True := True.intro");
        result["search"]["fresh"] = json!({
            "declaration":"fresh","target":"True","budget":32,"work":1,"status":"found",
            "context":[],"candidates":[{"lemma":"True.intro","type":"True","term":"True.intro",
            "remaining":[],"metaChecked":true,"verified":false}]
        });
        validate_result(&result, &params).unwrap();
        for (path, val) in [
            ("/expansions/fresh", json!("⋯")),
            ("/search/fresh/work", json!(33)),
            ("/search/fresh/candidates/0/verified", json!(true)),
            ("/search/fresh/candidates/0/remaining", json!(["False"])),
            ("/search/fresh/status", json!("unresolved")),
        ] {
            let mut bad = result.clone();
            *bad.pointer_mut(path).unwrap() = val;
            assert!(validate_result(&bad, &params).is_err());
        }
    }
}
