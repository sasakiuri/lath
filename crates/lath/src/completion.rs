//! Explain a fresh derivation. Only the verifier supplies a verdict.
//! No API accepts a stored trace, a proposed proof term or a checked flag.

use crate::{derive, mir, settings::sha256, worker::Worker};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};

/// Determine the available local evidence without starting Lean.
pub fn inspect(source: &str, unit: &str, budget: u16) -> Value {
    explain(derive::compile(source, unit, budget), source, unit, budget)
}

/// Check the complete original manuscript before reporting checked evidence.
pub fn verify(worker: &mut Worker, source: &str, unit: &str, budget: u16) -> Value {
    explain(
        derive::verify(worker, source, unit, budget),
        source,
        unit,
        budget,
    )
}

// Only a fresh checked explanation may retain a live replay capability.
pub(crate) fn verify_live(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    budget: u16,
    checked: &mut Option<crate::worker::Reply>,
    unrepresented: fn(&Value) -> Vec<Value>,
) -> Value {
    let result = derive::verify_live(worker, source, unit, budget, checked, unrepresented);
    let report = explain(result, source, unit, budget);
    if report["verified"] != true {
        *checked = None;
    }
    report
}

fn explain(mut report: Value, source: &str, unit: &str, budget: u16) -> Value {
    let mut view = json!({
        "version":1, "source":[0,source.len()], "budget":budget, "work":0,
        "evidence":"unavailable", "declarations":[], "entries":[]
    });
    if report["resolution"]["mir"].is_object() || report["verified"] == true {
        match summary(&report, source, unit, budget) {
            Some((declarations, entries, work)) => {
                view["work"] = json!(work);
                view["entries"] = Value::Array(entries);
                view["declarations"] = Value::Array(declarations);
                if report["verified"] == true {
                    view["evidence"] = json!("checked");
                }
            }
            None => {
                report["verified"] = json!(false);
                report["state"] = json!("unavailable");
                report["diagnostics"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"code":"completion.incomplete_evidence","span":[0,source.len()]}));
            }
        }
    }
    report["completion"] = view;
    report
}

fn range(span: &Value, text: &str) -> Option<(usize, usize)> {
    let start = usize::try_from(span[0].as_u64()?).ok()?;
    let end = usize::try_from(span[1].as_u64()?).ok()?;
    text.get(start..end).filter(|s| !s.is_empty())?;
    Some((start, end))
}

// Keep declaration-level evidence at its actual granularity. The two Core
// graphs and all dependency records remain available in the raw report.
fn declaration(row: &Value, span: &Value, index: usize, report: &Value) -> Option<Value> {
    let name = row["name"].as_str()?;
    let mut result = json!({"id":row["id"], "name":name, "source":span, "index":null,
        "term":null, "instances":null, "axioms":null, "dependencies":null});
    if report["verified"] == true {
        let decl = &report["first"]["result"]["declarations"][index];
        let inventory = &report["audit"]["inventories"]["first"][name];
        if decl["name"] != name
            || report["emission"]["names"][index] != name
            || inventory["axioms"] != decl["axioms"]
        {
            return None;
        }
        crate::evidence::validate_declaration(decl).ok()?;
        result["index"] = json!(index);
        result["term"] = json!(decl["bodyExpr"]["root"].as_u64()?);
        result["instances"] = decl["instances"].clone();
        result["axioms"] = json!(inventory["axioms"].as_array()?);
        result["dependencies"] = json!(inventory["dependencies"].as_array()?);
    }
    Some(result)
}

fn rows(list: &Value) -> Option<HashMap<&str, &Value>> {
    let mut map = HashMap::new();
    for row in list.as_array()? {
        if map.insert(row["id"].as_str()?, row).is_some() {
            return None;
        }
    }
    Some(map)
}

fn root_proof(trace: &Value) -> Option<(&str, Vec<&Value>)> {
    let links = trace["links"].as_array()?;
    let root = links.last()?;
    if trace["root"].as_u64()? != (links.len() - 1) as u64
        || !mir::alpha(&root["goal"], &trace["reduced"])
    {
        return None;
    }
    // Each proof is flattened as a tree in postorder. Every link must
    // consume exactly the immediately preceding complete subtrees.
    let mut stack = Vec::new();
    for (index, link) in links.iter().enumerate() {
        let children = link["inputs"].as_array()?;
        link["term"].as_str().filter(|s| !s.trim().is_empty())?;
        link["rule"].as_str().filter(|s| !s.trim().is_empty())?;
        for child in children.iter().rev() {
            if stack.pop()? != usize::try_from(child.as_u64()?).ok()? {
                return None;
            }
        }
        stack.push(index);
    }
    if stack.len() != 1 {
        return None;
    }
    let inputs = root["inputs"]
        .as_array()?
        .iter()
        .map(|key| links.get(usize::try_from(key.as_u64()?).ok()?))
        .collect::<Option<Vec<_>>>()?;
    Some((root["term"].as_str()?, inputs))
}

fn summary(
    report: &Value,
    source: &str,
    unit: &str,
    budget: u16,
) -> Option<(Vec<Value>, Vec<Value>, u64)> {
    let resolution = &report["resolution"];
    let syntax = rows(&resolution["mir"]["syntax"])?;
    let nodes = rows(&resolution["mir"]["nodes"])?;
    // A declaration's wrapper owns any explicit visibility keyword.
    let mut wrappers = HashMap::new();
    for row in syntax.values().filter(|r| r["kind"] == "declaration") {
        let key = row["children"].as_array()?.last()?.as_str()?;
        if wrappers.insert(key, &row["span"]).is_some() {
            return None;
        }
    }
    let span = |id: &str| -> Option<&Value> {
        let node = nodes.get(id)?;
        let key = node["origin"].as_str()?;
        if node["kind"] == "declaration" {
            return wrappers.get(key).copied();
        }
        Some(&syntax.get(key)?["span"])
    };
    let checked = report["verified"].as_bool()?;
    let units = resolution["declarations"].as_array()?;
    let emission = &report["emission"];
    if report["unit"] != unit
        || report["revision"] != sha256(source.as_bytes())
        || checked != (report["state"] == "verified")
    {
        return None;
    }
    if checked
        && (units.is_empty()
            || resolution["complete"] != true
            || report["baseline"]["version"] != 2
            || report["baseline"]["unit"] != unit
            || report["baseline"]["revision"] != report["revision"]
            || !report["baseline"]["holes"].as_array()?.is_empty()
            || report["baseline"]["targets"].as_array()?.len() != units.len()
            || report["audit"]["comparison"]["unit"] != unit
            || report["audit"]["comparison"]["revision"] != report["revision"]
            || !report["diagnostics"].as_array()?.is_empty()
            || emission["names"].as_array()?.len() != units.len()
            || report["audit"]["audited"] != true
            || report["audit"]["comparison"]["corresponds"] != true
            || report["audit"]["inventories"]["first"] != report["audit"]["inventories"]["second"]
            || report["first"]["result"]["declarations"].as_array()?.len() != units.len()
            || report["first"]["result"]["declarations"]
                != report["second"]["result"]["declarations"])
    {
        return None;
    }
    let mut declarations = Vec::new();
    let mut owners = BTreeMap::new();
    for (index, d) in units.iter().enumerate() {
        let bounds = span(d["id"].as_str()?)?;
        let (start, end) = range(bounds, source)?;
        owners.insert(start, (end, &d["name"]));
        declarations.push(declaration(d, bounds, index, report)?);
    }
    let traces = report["derivations"].as_array()?;
    let mut origins = HashMap::new();
    if !emission.is_null() {
        let code = emission["code"].as_str()?;
        let mut mappings = emission["origins"].as_array()?.iter();
        for node in resolution["mir"]["nodes"].as_array()?.iter().filter(|n| {
            matches!(
                n["kind"].as_str(),
                Some("declaration" | "branch" | "step" | "reason")
            )
        }) {
            let id = node["id"].as_str()?;
            let mapping = mappings.next()?;
            if mapping["id"] != id || &mapping["source"] != span(id)? {
                return None;
            }
            range(&mapping["source"], source)?;
            range(&mapping["generated"], code)?;
            origins.insert(id, mapping);
        }
        if mappings.next().is_some() {
            return None;
        }
    }
    let mut next = 0;
    let mut entries = Vec::new();
    let mut work = HashMap::new();
    for o in resolution["obligations"].as_array()? {
        let step = o["step"].as_str()?;
        let reason = o["reason"].as_str().unwrap_or(step);
        let position = span(step)?;
        let (start, end) = range(position, source)?;
        let (_, (limit, name)) = owners.range(..=start).next_back()?;
        if end > *limit {
            return None;
        }
        let origin = span(reason)?;
        let (from, to) = range(origin, source)?;
        if from < start || to > end {
            return None;
        }
        let form = nodes.get(reason)?["form"].as_str()?;
        let derived = matches!(form, "method" | "automatic" | "since" | "conclusion");
        let mut entry = json!({"step":step,"reason":o["reason"],"name":o["name"],"goal":o["goal"],
            "context":o["context"],"premises":o["premises"],"declaration":name,"source":position,
            "origin":origin,"generated":null,"budget":budget,"work":0,"trace":null,"term":null,
            "conditions":[],"blockedOn":null,"residual":o["goal"],"status":"unattempted"});
        if let Some(t) = traces.get(next).filter(|t| {
            derived && t["step"] == step && t["reason"] == o["reason"] && t["name"] == o["name"]
        }) {
            let amount = t["work"].as_u64()?;
            if amount > u64::from(budget) || t["budget"] != budget || t["goal"] != o["goal"] {
                return None;
            }
            // The second row of a since block includes its first row's work.
            if work
                .insert(step, amount)
                .is_some_and(|earlier| earlier > amount || t["name"] != "since")
            {
                return None;
            }
            entry["trace"] = json!(next);
            entry["work"] = json!(amount);
            next += 1;
            if t["error"].is_string() {
                entry["status"] = json!("failed");
                entry["blockedOn"] = t["blockedOn"].clone();
            } else {
                let (term, conditions) = root_proof(t)?;
                entry["term"] = json!(term);
                entry["conditions"] = json!(conditions);
            }
        }
        if !emission.is_null() {
            let mapping = origins.get(reason)?;
            let code = emission["code"].as_str()?;
            let (a, b) = range(&mapping["generated"], code)?;
            entry["generated"] = mapping["generated"].clone();
            if !derived {
                entry["term"] = json!(&code[a..b]);
            } else if !code[a..b].contains(entry["term"].as_str()?) {
                return None;
            }
        }
        if entry["term"].is_string() {
            entry["residual"] = Value::Null;
            entry["status"] = json!(if checked { "checked" } else { "candidate" });
        } else if checked {
            return None;
        }
        entries.push(entry);
    }
    if next != traces.len() {
        return None;
    }
    Some((declarations, entries, work.values().sum()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "lemma step\nlet x, y : ℝ\nassume h : 0 < y\nshow x < x + y\nproof\nby adding a positive quantity\nend\n";

    #[test]
    fn direct_conditions_keep_the_scoped_local_identity() {
        let report = inspect(SOURCE, "Local", 512);
        let entry = &report["completion"]["entries"][0];
        let input = &entry["conditions"][0];
        assert_eq!(entry["status"], "candidate");
        assert_eq!(input["rule"], "local");
        assert_eq!(input["term"], "«h»");
        let id = input["source"].as_str().unwrap();
        assert_eq!(input["goal"], entry["premises"][id]);
        assert!(entry["blockedOn"].is_null());
        let wrong = SOURCE.replace("0 < y", "y < 0");
        let rejected = inspect(&wrong, "Local", 512);
        let failed = &rejected["completion"]["entries"][0];
        assert_eq!(failed["status"], "failed");
        assert_eq!(failed["blockedOn"], input["goal"]);
        assert_ne!(failed["blockedOn"], failed["premises"][id]);
        assert_eq!(failed["residual"], entry["goal"]);
        assert!(failed["term"].is_null());
        assert_eq!(rejected["verified"], false);
    }

    #[test]
    fn temporary_assumptions_do_not_escape_their_scope() {
        for goal in ["¬P", "P → Q"] {
            let source = format!(
                "lemma scoped\nlet P, Q : Prop\nshow {goal}\nproof\nby automatic reasoning\nend\n"
            );
            let result = inspect(&source, "Scoped", 512);
            assert_eq!(result["diagnostics"][0]["code"], "derive.unresolved");
            let row = &result["completion"]["entries"][0];
            assert_eq!(row["status"], "failed");
            assert!(row["blockedOn"].is_null());
            assert_eq!(row["residual"], row["goal"]);
        }
    }

    #[test]
    fn malformed_trace_or_origin_cannot_explain_a_proof() {
        let original = derive::compile(SOURCE, "Trace", 512);
        for (path, bad) in [
            ("/revision", json!("stale")),
            ("/unit", json!("Other")),
            ("/derivations/0/links/0/inputs", json!([0])),
            ("/derivations/0/links/1/inputs", json!([])),
            ("/derivations/0/step", json!("foreign")),
            ("/derivations/0/budget", json!(513)),
            ("/derivations/0/work", json!(513)),
            ("/derivations/0/root", json!(0)),
            ("/derivations/0/links/1/term", json!("other")),
            ("/derivations/0/links/1/inputs", json!([1])),
            ("/emission/origins/1/id", json!("duplicate")),
            ("/emission/origins/2/source", json!([1, 2])),
            ("/emission/origins/2/generated", json!([0, usize::MAX])),
        ] {
            let mut broken = original.clone();
            *broken.pointer_mut(path).unwrap() = bad;
            let report = explain(broken, SOURCE, "Trace", 512);
            assert_eq!(report["state"], "unavailable", "{path}");
            assert_eq!(report["verified"], false);
            assert_eq!(report["completion"]["evidence"], "unavailable");
            assert_eq!(
                report["diagnostics"][0]["code"],
                "completion.incomplete_evidence"
            );
        }
    }

    #[test]
    fn syntax_failure_carries_no_invented_goal() {
        for source in ["", "-- π\r\n", "theorem incomplete\n  show\n"] {
            let report = inspect(source, "Malformed", 512);
            assert_eq!(report["state"], "rejected");
            assert_eq!(report["diagnostics"][0]["code"], "syntax.invalid");
            assert_eq!(report["completion"]["source"], json!([0, source.len()]));
            assert_eq!(report["completion"]["entries"], json!([]));
            assert_eq!(report["completion"]["work"], 0);
        }
    }

    #[test]
    #[cfg(feature = "qualification")]
    fn missing_evidence_and_cancellation_withhold_credit() {
        let mut worker = Worker::start(std::time::Duration::from_secs(180)).unwrap();
        let source="lemma kept\nlet P : Prop\nassume given : P\nshow P\nproof\nby automatic reasoning\nend\n";
        let unit = "Checked";
        let original = derive::verify(&mut worker, source, unit, 512);
        assert_eq!(original["verified"], true, "{}", original["diagnostics"]);
        assert_eq!(
            explain(original.clone(), source, unit, 512)["completion"]["evidence"],
            "checked"
        );
        for path in [
            "/audit/inventories/first/kept/axioms",
            "/audit/inventories/first/kept/dependencies",
            "/first/result/declarations/0/instances",
            "/first/result/declarations/0/bodyExpr",
            "/second/result/declarations/0/bodyExpr",
            "/audit/inventories/second/kept/axioms",
            "/emission",
            "/baseline/targets",
            "/baseline/revision",
            "/baseline/holes",
            "/second/result/declarations",
            "/audit/comparison/corresponds",
        ] {
            let mut broken = original.clone();
            broken.pointer_mut(path).unwrap().take();
            let result = explain(broken, source, unit, 512);
            assert_eq!(result["state"], "unavailable", "{path}");
            assert_eq!(result["verified"], false);
            assert_eq!(result["completion"]["evidence"], "unavailable");
        }
        worker.cancellation().cancel();
        let cancelled = verify(&mut worker, source, unit, 512);
        assert_eq!(cancelled["state"], "unavailable");
        assert_eq!(cancelled["verified"], false);
        assert_eq!(cancelled["completion"]["evidence"], "unavailable");
        assert!(cancelled["completion"]["declarations"][0]["axioms"].is_null());
    }
}
