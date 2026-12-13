//! Validate the optional protocol-v2 kernel dependency graph. The adapter
//! supplies direct edges for imports. For local roots the checked Core DAGs
//! give us a second source for every edge, including projection structures.

use crate::evidence::{array, fields, require, text, ALLOWED};
use serde_json::{json, Map, Value};
use std::collections::{BTreeSet, HashMap};

type Check<T> = Result<T, String>;

struct Node<'a> {
    name: &'a str,
    kind: &'a str,
    edges: Vec<usize>,
    local: Option<&'a Value>,
}

fn check_root(row: &Value, root: usize, nodes: &[Node<'_>]) -> Check<()> {
    let node = &nodes[root];
    require(
        matches!(node.kind, "def" | "theorem") && row["kind"] == node.kind,
        "wrong closure root kind",
    )?;
    let mut direct = BTreeSet::new();
    for side in ["typeExpr", "bodyExpr"] {
        for expr in array(&row[side]["nodes"])? {
            if expr["kind"] == "const" || expr["kind"] == "proj" {
                direct.insert(text(&expr["name"])?);
            }
        }
    }
    require(
        direct
            .into_iter()
            .eq(node.edges.iter().map(|&i| nodes[i].name)),
        "closure root differs from checked Core",
    )
}

fn graph(result: &Value) -> Check<Vec<Node<'_>>> {
    let rows = array(&result["closure"])?;
    let mut nodes = Vec::with_capacity(rows.len());
    let mut ids = HashMap::with_capacity(rows.len());
    let mut previous = None;
    for row in rows {
        fields(row, &["name", "kind", "dependencies"])?;
        let name = text(&row["name"])?;
        let kind = text(&row["kind"])?;
        require(
            previous.is_none_or(|prior| prior < name),
            "duplicate or unordered closure node",
        )?;
        require(
            matches!(
                kind,
                "def" | "theorem" | "axiom" | "opaque" | "quot" | "ctor" | "rec" | "inductive"
            ) && name != "sorryAx"
                && (!ALLOWED.contains(&name) || kind == "axiom"),
            "invalid dependency kind or admission",
        )?;
        previous = Some(name);
        ids.insert(name, nodes.len());
        nodes.push(Node {
            name,
            kind,
            edges: vec![],
            local: None,
        });
    }

    let declarations = array(&result["declarations"])?;
    require(!declarations.is_empty(), "empty closure audit")?;
    for row in declarations
        .iter()
        .chain(array(&result["auxiliaryEvidence"])?)
    {
        let name = text(&row["name"])?;
        let &i = ids.get(name).ok_or("missing closure root")?;
        require(
            nodes[i].local.replace(row).is_none(),
            "duplicate closure root",
        )?;
    }
    for (i, row) in rows.iter().enumerate() {
        let mut previous = None;
        for dep in array(&row["dependencies"])? {
            let &j = ids.get(text(dep)?).ok_or("unknown closure dependency")?;
            // Sorted node positions preserve UTF-8 name order, including
            // across non-ASCII names. Imported constants predate this request.
            require(
                previous.is_none_or(|prior| prior < j),
                "duplicate or unordered closure dependency",
            )?;
            require(
                nodes[i].local.is_some() || nodes[j].local.is_none(),
                "import depends on local declaration",
            )?;
            previous = Some(j);
            nodes[i].edges.push(j);
        }
        if let Some(local) = nodes[i].local {
            check_root(local, i, &nodes)?;
        }
    }
    Ok(nodes)
}

// A small wire graph can expand quadratically across many requested roots.
// Refuse to publish a partial inventory when either resource runs out.
fn charge(remaining: &mut usize, cost: usize) -> Check<()> {
    *remaining = remaining
        .checked_sub(cost)
        .ok_or("dependency closure limit")?;
    Ok(())
}

fn scan(result: &Value, materialize: bool) -> Check<Value> {
    let nodes = graph(result)?;
    let mut work = 16 * 1024 * 1024;
    let mut bytes = 32 * 1024 * 1024;
    let mut output = Map::new();
    // A mark is the index of the last root visiting the node. Do not reset
    // these marks between walks: untouched entries expose extra graph rows.
    let mut marks = vec![None; nodes.len()];
    for (root, node) in nodes.iter().enumerate() {
        let Some(row) = node.local else { continue };
        let mut dependencies = vec![];
        let mut axioms = vec![];
        let mut pending = vec![root];
        marks[root] = Some(root);
        while let Some(i) = pending.pop() {
            let current = &nodes[i];
            charge(&mut work, current.edges.len() + 1)?;
            if current.kind == "axiom" {
                axioms.push(current.name);
            }
            if materialize && i != root {
                charge(
                    &mut bytes,
                    current.name.len() + std::mem::size_of::<Value>(),
                )?;
                dependencies.push(current.name);
            }
            for &j in &current.edges {
                // Inductives and recursors in the imported environment can
                // mutually refer to each other. A local cyclic proof cannot.
                require(j != root, "cyclic local declaration")?;
                if marks[j] != Some(root) {
                    marks[j] = Some(root);
                    pending.push(j);
                }
            }
        }
        axioms.sort_unstable();
        require(
            array(&row["axioms"])?
                .iter()
                .map(Value::as_str)
                .eq(axioms.iter().copied().map(Some)),
            "inconsistent transitive axioms",
        )?;
        if materialize {
            dependencies.sort_unstable();
            output.insert(
                node.name.to_owned(),
                json!({"dependencies":dependencies, "axioms":axioms}),
            );
        }
    }
    require(
        marks.iter().all(Option::is_some),
        "unreachable closure node",
    )?;
    Ok(Value::Object(output))
}

pub(super) fn validate(result: &Value) -> Check<()> {
    scan(result, false).map(|_| ())
}

/// Call after validating the worker response and its requested audit version.
pub(crate) fn inventories(result: &Value) -> Check<Value> {
    scan(result, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evidence::{validate_params, validate_result};

    fn request() -> Value {
        json!({"code":"synthetic graph control","names":["root","view"],"closure":1})
    }

    fn declaration(name: &str, kind: &str, body: &str, axioms: &[&str]) -> Value {
        json!({
            "name":name,"kind":kind,"type":"True","levelParams":[],
            "imports":["Mathlib.Data.Real.Basic"],"instances":{"typeExpr":[],"bodyExpr":[]},
            "dependencies":["True",body],"axioms":axioms,
            "typeExpr":{"root":0,"nodes":[{"kind":"const","name":"True","levels":[]}]},
            "bodyExpr":{"root":0,"nodes":[{"kind":"const","name":body,"levels":[]}]}
        })
    }

    fn node(name: &str, kind: &str, dependencies: &[&str]) -> Value {
        json!({"name":name, "kind":kind, "dependencies":dependencies})
    }

    // Structural controls only. This synthetic graph exercises sharing across
    // declarations while exactly one of them has an axiom-bearing helper.
    fn report() -> Value {
        let mut aux = declaration("root._proof_1", "theorem", "hide", &["propext"]);
        aux["owner"] = json!("root");
        let root = declaration("root", "theorem", "root._proof_1", &["propext"]);
        let mut view = declaration("view", "def", "True.intro", &[]);
        view["bodyExpr"]["root"] = json!(1);
        view["bodyExpr"]["nodes"]
            .as_array_mut()
            .unwrap()
            .push(json!({"kind":"proj","name":"Carrier","index":0,"structure":0}));
        json!({
            "status":"accepted", "diagnostics":[],
            "timingsNs":{"elaboration":1,"audit":1,"search":1},
            "search":{}, "expansions":{},
            "auxiliaries":["root._proof_1"], "auxiliaryEvidence":[aux],
            "declarations":[root,view],
            "axioms":{"root":["propext"],"view":[]},
            "unapproved":{"root":[],"view":[]},
            "closure":[
                node("Carrier","inductive",&["Carrier.mk"]),
                node("Carrier.mk","ctor",&["Carrier"]),
                node("Carrier.rec","rec",&["Carrier","Carrier.mk"]),
                node("Quot","quot",&[]),
                node("True","inductive",&["True.intro"]),
                node("True.intro","ctor",&["True"]),
                node("hide","opaque",&["Carrier.rec","Quot","propext"]),
                node("propext","axiom",&[]),
                node("root","theorem",&["True","root._proof_1"]),
                node("root._proof_1","theorem",&["True","hide"]),
                node("view","def",&["Carrier","True","True.intro"])
            ]
        })
    }

    fn reject(graph: &Value) {
        assert!(validate_result(graph, &request()).is_err());
        assert!(inventories(graph).is_err());
    }

    #[test]
    fn requires_explicit_opt_in() {
        let mut request = request();
        validate_params(&request).unwrap();
        for bad in [
            json!(true),
            Value::Null,
            json!("1"),
            json!(0),
            json!(1.0),
            json!(2),
            json!(-1),
        ] {
            request["closure"] = bad;
            assert!(validate_params(&request).is_err());
        }
        request["closure"] = json!(1);
        let mut result = report();
        validate_result(&result, &request).unwrap();
        let mut legacy = request.clone();
        legacy.as_object_mut().unwrap().remove("closure");
        assert!(validate_result(&result, &legacy).is_err());
        result.as_object_mut().unwrap().remove("closure");
        validate_result(&result, &legacy).unwrap();
        reject(&result);
        // Early rejections have no verified environment to traverse.
        let mut early = json!({"status":"rejected","diagnostics":[
            {"severity":"error","message":"type error","line":1,"column":1}
        ]});
        validate_result(&early, &request).unwrap();
        early["closure"] = json!([]);
        assert!(validate_result(&early, &request).is_err());
    }

    #[test]
    fn reachable_inventory_with_cycles() {
        let result = report();
        validate_result(&result, &request()).unwrap();
        assert_eq!(
            inventories(&result).unwrap(),
            json!({
                "root": {"dependencies":["Carrier","Carrier.mk","Carrier.rec","Quot","True",
                            "True.intro","hide","propext","root._proof_1"],"axioms":["propext"]},
                "root._proof_1": {"dependencies":["Carrier","Carrier.mk","Carrier.rec","Quot",
                            "True","True.intro","hide","propext"],"axioms":["propext"]},
                "view": {"dependencies":["Carrier","Carrier.mk","True","True.intro"],"axioms":[]}
            })
        );
        let mut bad = result;
        bad["closure"][3]["dependencies"] = json!(["view"]);
        reject(&bad);
        // A root referring to itself is not an imported inductive cycle.
        let mut recursive = report();
        recursive["declarations"][1]["bodyExpr"]["nodes"][0]["name"] = json!("view");
        recursive["declarations"][1]["dependencies"] = json!(["True", "view"]);
        recursive["closure"][10]["dependencies"] = json!(["Carrier", "True", "view"]);
        reject(&recursive);
    }

    #[test]
    fn lifted_proofs_and_projections() {
        for (i, deps) in [
            (8, json!(["True"])),
            (9, json!(["True", "hide", "propext"])),
            (10, json!(["True", "True.intro"])),
            (10, json!(["Carrier", "True"])),
        ] {
            // Some of the added/removed edges change neither reachability
            // nor the axiom set. Root adjacency must still match Core.
            let mut r = report();
            r["closure"][i]["dependencies"] = deps;
            reject(&r);
        }
        let mut r = report();
        r["declarations"][1]["bodyExpr"]["nodes"][1]["name"] = json!("Other");
        reject(&r);
        let mut r = report();
        r["closure"][9]["kind"] = json!("def");
        reject(&r);
    }

    #[test]
    fn rejects_changed_nodes_and_edges() {
        for (key, bad) in [
            ("kind", json!("untrusted")),
            ("name", json!("")),
            ("name", json!("\0")),
            ("dependencies", json!("propext")),
            ("dependencies", json!([0])),
            (
                "dependencies",
                json!(["Carrier.rec", "Quot", "Quot", "propext"]),
            ),
            ("dependencies", json!(["Quot", "Carrier.rec", "propext"])),
            (
                "dependencies",
                json!(["Carrier.rec", "Missing", "Quot", "propext"]),
            ),
            ("verified", json!(true)),
        ] {
            let mut r = report();
            r["closure"][6][key] = bad;
            reject(&r);
        }
        let mut r = report();
        r["closure"].as_array_mut().unwrap().swap(3, 4);
        reject(&r);
        let mut unicode = report();
        unicode["closure"][3]["dependencies"] = json!(["λ", "ℕ"]);
        unicode["closure"]
            .as_array_mut()
            .unwrap()
            .extend([node("λ", "def", &[]), node("ℕ", "def", &[])]);
        validate_result(&unicode, &request()).unwrap();
        unicode["closure"][3]["dependencies"] = json!(["ℕ", "λ"]);
        reject(&unicode);
        let mut r = report();
        let duplicate = r["closure"][4].clone();
        r["closure"].as_array_mut().unwrap().insert(4, duplicate);
        reject(&r);
    }

    #[test]
    fn rejects_wrong_axiom_sets() {
        let mut hidden = report();
        hidden["closure"][6]["kind"] = json!("axiom");
        reject(&hidden);
        hidden["axioms"]["root"] = json!(["hide", "propext"]);
        hidden["declarations"][0]["axioms"] = json!(["hide", "propext"]);
        hidden["auxiliaryEvidence"][0]["axioms"] = json!(["hide", "propext"]);
        hidden["unapproved"]["root"] = json!(["hide"]);
        assert!(validate_result(&hidden, &request()).is_err());
        hidden["status"] = json!("audit_failed");
        validate_result(&hidden, &request()).unwrap();
        let mut r = report();
        r["auxiliaryEvidence"][0]["axioms"] = json!([]);
        reject(&r);
        let mut r = report();
        r["axioms"]["view"] = json!(["propext"]);
        r["declarations"][1]["axioms"] = json!(["propext"]);
        reject(&r);
        let mut r = report();
        r["closure"][7]["kind"] = json!("def");
        reject(&r);
        // Even a hidden admission falsely labelled as a safe definition
        // must not disappear from the policy check.
        let mut r = report();
        r["closure"][6]["dependencies"] = json!(["Carrier.rec", "Quot", "propext", "sorryAx"]);
        r["closure"]
            .as_array_mut()
            .unwrap()
            .insert(10, node("sorryAx", "def", &[]));
        reject(&r);
    }

    #[test]
    fn rejects_incomplete_graphs() {
        for i in 0..report()["closure"].as_array().unwrap().len() {
            let mut r = report();
            r["closure"].as_array_mut().unwrap().remove(i);
            reject(&r);
        }
        for key in ["name", "kind", "dependencies"] {
            let mut r = report();
            r["closure"][2].as_object_mut().unwrap().remove(key);
            reject(&r);
        }
        let mut r = report();
        r["closure"]
            .as_array_mut()
            .unwrap()
            .push(node("z", "opaque", &[]));
        reject(&r);
        r["closure"] = Value::Null;
        reject(&r);
    }
}
