//! Public T03 replay controls. Each expected reading is handwritten.
//! Check the live Core evidence independently of the conversion comparator.
#![cfg(all(feature = "qualification", target_os = "linux"))]

#[path = "common/explicit_inputs.rs"]
mod explicit_inputs;
#[macro_use]
#[path = "common/lean_inputs.rs"]
mod lean_inputs;

use lath_preview::{
    conversion::{
        natural::{compare, from_lath, from_lean},
        recover,
    },
    lean_import,
    worker::Worker,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Duration,
};

const BUDGET: u16 = 512;
const PICK: &str = doc!("theorem pick (P : Prop) (h k : P) : P := h");
const PICK_LATH: &str =
    "theorem pick\nlet P : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby h\nend";
const SYMM: &str = doc!("theorem reverseEq (a b : ℕ) (h k : a = b) : b = a := Eq.symm h");

fn worker() -> Worker {
    Worker::start(Duration::from_secs(180)).expect("pinned worker")
}

fn hash(source: &str) -> String {
    use std::fmt::Write;
    let mut hex = String::new();
    for b in Sha256::digest(source.as_bytes()) {
        write!(&mut hex, "{b:02x}").unwrap();
    }
    hex
}

fn list(x: &Value) -> &[Value] {
    x.as_array().expect("required array")
}
fn text(x: &Value) -> &str {
    x.as_str().expect("required string")
}
fn index(x: &Value) -> usize {
    x.as_u64().expect("required index") as usize
}
fn excerpt<'a>(source: &'a str, span: &Value) -> &'a str {
    assert_eq!(list(span).len(), 2);
    &source[index(&span[0])..index(&span[1])]
}

fn outcome(r: &Value, id: &str, source: &str, status: &str, class: &str) {
    assert_eq!(r["unit"], id);
    assert_eq!(r["version"], 1);
    assert_eq!(r["source"], source);
    assert_eq!(r["revision"], hash(source));
    assert_eq!(
        r["environment"]["lean"],
        include_str!("../../../lean-toolchain").trim()
    );
    assert_eq!(
        r["environment"]["mathlib"],
        "c44e0c8ee63ca166450922a373c7409c5d26b00b"
    );
    assert_eq!(r["environment"]["protocol"], 2);
    assert_eq!(recover(r).unwrap(), source);
    assert_eq!(r["status"], status, "{id}: {}", r["diagnostics"]);
    assert_eq!(r["class"], class, "{id}: {}", r["reconstructed"]);
    let yes = status == "converted";
    assert_eq!(r["verified"], yes);
    assert_eq!(r["converted"], yes);
    assert_eq!(r["dependsOnRetainedSource"], status == "retained");
    assert_eq!(r["fidelity"]["naturalWording"], yes && class == "natural");
    assert_eq!(
        r["fidelity"]["proofStructure"],
        if yes { "checked" } else { "unchecked" }
    );
    if !yes {
        assert!(!list(&r["diagnostics"]).is_empty(), "{id}");
    }
}

// Walk paired nodes by edge role. Different DAG sharing and binder labels
// are harmless, but every other field including universe and binder data,
// the order of operands and the positions of instance arguments must agree.
fn same_term(a: &Value, b: &Value, key: &str) -> bool {
    let nodes = |x: &Value| -> usize { index(&x[key]["root"]) };
    let mut todo = vec![(nodes(a), nodes(b))];
    let mut seen = BTreeSet::new();
    while let Some((i, j)) = todo.pop() {
        if !seen.insert((i, j)) {
            continue;
        }
        let mut l = list(&a[key]["nodes"])[i].clone();
        let mut r = list(&b[key]["nodes"])[j].clone();
        if list(&a["instances"][key]).contains(&json!(i))
            != list(&b["instances"][key]).contains(&json!(j))
            || l["kind"] != r["kind"]
        {
            return false;
        }
        let kind = text(&l["kind"]);
        let edges: &[&str] = match kind {
            "app" => &["argument", "function"],
            "lambda" | "forall" => &["body", "domain"],
            "let" => &["body", "value", "type"],
            "proj" => &["structure"],
            "const" | "sort" | "bvar" | "nat" | "string" => &[],
            _ => panic!("unknown Core kind {kind}"),
        };
        if matches!(kind, "lambda" | "forall" | "let") {
            for x in [&mut l, &mut r] {
                x.as_object_mut().unwrap().remove("name").unwrap();
            }
        }
        for &edge in edges {
            let pair = (index(&l[edge]), index(&r[edge]));
            assert!(pair.0 < i && pair.1 < j);
            todo.push(pair);
            l[edge] = Value::Null;
            r[edge] = Value::Null;
        }
        if l != r {
            return false;
        }
    }
    true
}

fn equivalent(a: &Value, b: &Value) {
    for key in ["closure", "axioms", "unapproved", "auxiliaries"] {
        assert!(a.get(key).is_some() && a[key] == b[key], "{key}");
    }
    for key in ["declarations", "auxiliaryEvidence"] {
        let (xs, ys) = (list(&a[key]), list(&b[key]));
        assert_eq!(xs.len(), ys.len());
        for (x, y) in xs.iter().zip(ys) {
            for f in [
                "name",
                "kind",
                "owner",
                "levelParams",
                "imports",
                "dependencies",
                "axioms",
            ] {
                assert_eq!(x[f], y[f], "{} {f}", x["name"]);
            }
            assert!(same_term(x, y, "typeExpr"));
            assert!(same_term(x, y, "bodyExpr"));
        }
    }
}

// Derive the reachable inventory from the original worker graph, including
// imported cycles. Never treat two identical missing inventories as a match.
fn inventories(result: &Value, expected: &Value) {
    let closure = list(&result["closure"]);
    let graph: BTreeMap<_, _> = closure.iter().map(|x| (text(&x["name"]), x)).collect();
    assert_eq!(graph.len(), closure.len());
    assert!(!graph.contains_key("sorryAx"));
    let mut all = BTreeSet::new();
    let mut names = BTreeSet::new();
    for decl in list(&result["declarations"])
        .iter()
        .chain(list(&result["auxiliaryEvidence"]))
    {
        let name = text(&decl["name"]);
        assert!(names.insert(name));
        assert_eq!(decl["kind"], graph[name]["kind"]);
        let direct: BTreeSet<_> = ["typeExpr", "bodyExpr"]
            .into_iter()
            .flat_map(|key| list(&decl[key]["nodes"]))
            .filter(|node| matches!(node["kind"].as_str(), Some("const" | "proj")))
            .map(|node| text(&node["name"]))
            .collect();
        assert_eq!(decl["dependencies"], json!(direct));
        assert_eq!(graph[name]["dependencies"], json!(direct));
        let mut found = BTreeSet::new();
        let mut pending = vec![name];
        while let Some(next) = pending.pop() {
            if found.insert(next) {
                pending.extend(list(&graph[next]["dependencies"]).iter().map(text));
            }
        }
        all.extend(found.iter().copied());
        found.remove(name);
        let axioms: Vec<_> = found
            .iter()
            .copied()
            .filter(|n| graph[n]["kind"] == "axiom")
            .collect();
        assert!(axioms
            .iter()
            .all(|n| matches!(*n, "propext" | "Classical.choice" | "Quot.sound")));
        assert_eq!(decl["axioms"], json!(axioms));
        assert_eq!(expected[name]["axioms"], json!(axioms));
        assert_eq!(expected[name]["dependencies"], json!(found));
    }
    assert_eq!(expected.as_object().unwrap().len(), names.len());
    assert_eq!(all.len(), graph.len());
}

fn accepted<'a>(exchange: &'a Value, last: &mut u64) -> &'a Value {
    let id = exchange["request"]["id"].as_u64().unwrap();
    assert!(id > *last, "stale or unordered reply");
    *last = id;
    assert_eq!(exchange["request"]["params"]["closure"], 1);
    let result = &exchange["result"];
    assert_eq!(result["status"], "accepted");
    assert!(!list(&result["closure"]).is_empty());
    assert!(!list(&result["declarations"]).is_empty());
    result
}

fn checked<'a>(r: &'a Value, source: &str, budget: u16, last: &mut u64) -> &'a Value {
    assert_eq!(r["state"], "verified", "{}", r["diagnostics"]);
    assert_eq!(r["verified"], true);
    assert_eq!(r["revision"], hash(source));
    assert_eq!(r["baseline"]["revision"], r["revision"]);
    assert_eq!(r["audit"]["comparison"]["corresponds"], true);
    assert_eq!(r["audit"]["audited"], true);
    assert_eq!(r["audit"]["policy"]["additional"], json!([]));
    for stage in ["original", "resolved"] {
        accepted(&r["baseline"][stage], last);
    }
    let first = accepted(&r["first"], last);
    let second = accepted(&r["second"], last);
    let request = &r["first"]["request"]["params"];
    assert_eq!(request, &r["second"]["request"]["params"]);
    assert_eq!(request["code"], r["emission"]["code"]);
    assert_eq!(request["names"], r["emission"]["names"]);
    equivalent(first, second);
    let inventories = &r["audit"]["inventories"];
    assert_eq!(inventories["first"], inventories["second"]);
    let view = &r["completion"];
    assert_eq!(view["version"], 1);
    assert_eq!(view["budget"], budget);
    assert_eq!(view["source"], json!([0, source.len()]));
    assert_eq!(view["evidence"], "checked");
    assert_eq!(
        list(&view["declarations"]).len(),
        list(&first["declarations"]).len()
    );
    for (i, d) in list(&view["declarations"]).iter().enumerate() {
        let root = &first["declarations"][i];
        let name = text(&root["name"]);
        assert_eq!(d["index"], i);
        assert_eq!(d["name"], name);
        assert_eq!(d["term"], root["bodyExpr"]["root"]);
        assert_eq!(d["instances"], root["instances"]);
        assert_eq!(
            d["dependencies"],
            inventories["first"][name]["dependencies"]
        );
        assert_eq!(d["axioms"], root["axioms"]);
        assert!(excerpt(source, &d["source"]).contains(name));
    }
    let entries = list(&view["entries"]);
    assert_eq!(entries.len(), list(&r["resolution"]["obligations"]).len());
    let mut traces = 0usize;
    for step in entries {
        assert_eq!(step["status"], "checked");
        assert!(step["residual"].is_null());
        assert!(!excerpt(source, &step["origin"]).is_empty());
        let code = excerpt(text(&r["emission"]["code"]), &step["generated"]);
        assert!(code.contains(text(&step["term"])));
        if step["trace"].is_u64() {
            assert_eq!(step["trace"], traces);
            let proof = &r["derivations"][traces];
            let root = &proof["links"][index(&proof["root"])];
            assert_eq!(root["term"], step["term"]);
            assert_eq!(proof["work"], step["work"]);
            assert!(index(&step["work"]) <= usize::from(budget));
            traces += 1;
        }
    }
    assert_eq!(list(&r["derivations"]).len(), traces);
    first
}

// A path identifies an occurrence, even if the same node occurs under
// several binders. Reconstruct its local scope as we follow the edges.
fn occurrence(body: &Value, path: &str) -> (usize, Vec<usize>) {
    let nodes = list(&body["nodes"]);
    let mut parts = path.split('.');
    assert_eq!(parts.next(), Some("bodyExpr"));
    let mut i = index(&body["root"]);
    let mut scope = Vec::new();
    for part in parts {
        let node = &nodes[i];
        if part == "body" && matches!(text(&node["kind"]), "lambda" | "forall" | "let") {
            scope.push(i);
        }
        i = index(&node[part]);
    }
    (i, scope)
}

fn paths(low: &Value, reading: &Value) {
    let body = &low["bodyExpr"];
    let nodes = list(&body["nodes"]);
    for key in ["name", "kind", "span"] {
        assert_eq!(reading[key], low[key]);
    }
    // A shared node may occur more than once in distinct scopes.
    for (role, kinds) in [
        ("bindings", &["lambda", "forall", "let"][..]),
        ("applications", &["app"][..]),
        ("uses", &["bvar"][..]),
        ("constants", &["const"][..]),
    ] {
        let expected: BTreeSet<_> = nodes
            .iter()
            .enumerate()
            .filter_map(|(i, node)| kinds.contains(&text(&node["kind"])).then_some(i))
            .collect();
        let found: BTreeSet<_> = list(&reading[role])
            .iter()
            .map(|row| index(&row["node"]))
            .collect();
        assert_eq!(found, expected, "{} {role}", reading["name"]);
    }
    for role in ["bindings", "premises", "applications", "uses", "constants"] {
        for row in list(&reading[role]) {
            let (i, scope) = occurrence(body, text(&row["path"]));
            assert_eq!(row["node"], i);
            let node = &nodes[i];
            match role {
                "bindings" => {
                    assert!(matches!(text(&node["kind"]), "lambda" | "forall" | "let"));
                    assert_eq!(row["name"], node["name"]);
                    assert_eq!(row["kind"], node["kind"]);
                    assert!(row["premise"].is_boolean());
                }
                "constants" => assert_eq!(row["name"], node["name"]),
                "premises" | "uses" => {
                    assert_eq!(node["kind"], "bvar");
                    assert_eq!(row["index"], node["index"]);
                    let binder = scope[scope.len() - 1 - index(&node["index"])];
                    assert_eq!(row["binder"], binder);
                    assert_eq!(row["name"], nodes[binder]["name"]);
                    if role == "premises" {
                        assert!(list(&reading["uses"]).contains(row));
                    }
                }
                "applications" => {
                    assert_eq!(node["kind"], "app");
                    for key in ["function", "argument", "binderInfo"] {
                        assert_eq!(row[key], node[key]);
                    }
                    let mut head = i;
                    while nodes[head]["kind"] == "app" {
                        head = index(&nodes[head]["function"]);
                    }
                    assert_eq!(row["head"], head);
                    if nodes[head]["kind"] == "const" {
                        assert_eq!(row["constant"], nodes[head]["name"]);
                    }
                }
                _ => unreachable!(),
            }
        }
    }
}

fn imported_source(r: &Value) -> &str {
    let emitted = text(&r["lean"]);
    if r["presentation"].is_null() {
        return emitted;
    }
    assert_eq!(r["language"], "lath");
    let export = &r["original"]["emission"];
    assert_eq!(export["code"], emitted);
    let presentation = &r["presentation"];
    let code = text(&presentation["code"]);
    assert_eq!(presentation["revision"], hash(code));
    let origins = list(&presentation["origins"]);
    let names = list(&export["names"]);
    assert_eq!(origins.len(), names.len());
    for (origin, name) in origins.iter().zip(names) {
        let previous = list(&export["origins"])
            .iter()
            .find(|record| record["id"] == origin["id"])
            .unwrap();
        assert_eq!(previous["source"], origin["source"]);
        assert_eq!(previous["generated"], origin["standalone"]);
        for (document, field) in [
            (text(&r["source"]), "source"),
            (code, "generated"),
            (emitted, "standalone"),
        ] {
            assert!(excerpt(document, &origin[field]).contains(text(name)));
        }
    }
    code
}

fn endpoints(r: &Value, names: &[&str], budget: u16) {
    let mut last = 0;
    let (import, export) = if r["language"] == "lath" {
        let original = &r["original"];
        assert_eq!(original["emission"]["code"], r["lean"]);
        let result = checked(original, text(&r["source"]), budget, &mut last);
        (&r["import"], Some(result))
    } else {
        assert_eq!(r["language"], "lean");
        assert_eq!(r["lath"], r["reconstructed"]);
        (&r["original"], None)
    };
    assert_eq!(import["source"], imported_source(r));
    assert_eq!(import["revision"], hash(imported_source(r)));
    assert_eq!(import["environment"], r["environment"]);
    assert_eq!(import["status"], "imported");
    assert_eq!(import["submitted"], true);
    let original = accepted(&import["evidence"], &mut last);
    if let Some(first) = export {
        equivalent(first, original);
    }
    let replay = &r["replay"];
    let reconstructed = text(&r["reconstructed"]);
    let candidate = checked(replay, reconstructed, budget, &mut last);
    equivalent(original, candidate);
    assert_eq!(
        r["lowLevel"]["inventories"],
        replay["audit"]["inventories"]["first"]
    );
    inventories(original, &r["lowLevel"]["inventories"]);
    let view = &r["reading"];
    assert_eq!(view["budget"], budget);
    assert_eq!(view["version"], 1);
    let low = list(&r["lowLevel"]["declarations"]);
    assert_eq!(names.len(), low.len());
    assert_eq!(names.len(), list(&original["declarations"]).len());
    assert_eq!(names.len(), list(&view["declarations"]).len());
    for (i, name) in names.iter().enumerate() {
        let decl = &low[i];
        assert_eq!(decl["name"], *name);
        let imported = &import["declarations"][i];
        assert_eq!(
            excerpt(text(&import["source"]), &decl["span"]),
            imported["source"]
        );
        assert_eq!(decl["provenance"], imported["provenance"]);
        for (key, value) in original["declarations"][i].as_object().unwrap() {
            assert_eq!(&decl[key], value, "{name} {key}");
        }
        paths(decl, &view["declarations"][i]);
    }
    for decision in list(&view["decisions"]) {
        let decl = low
            .iter()
            .find(|d| d["name"] == decision["declaration"])
            .unwrap();
        let step = &decl["layout"]["steps"][index(&decision["step"])];
        assert_eq!(step["kind"], decision["form"]);
        assert_eq!(step["span"], decision["span"]);
        assert!(!text(&decision["original"]).is_empty());
        if let Some(path) = decision["path"].as_str() {
            occurrence(&decl["bodyExpr"], path);
        }
    }
    if r["class"] == "natural" {
        assert!(!reconstructed.contains("by Lean "));
        assert_eq!(replay["resolution"]["libraryUses"], json!([]));
        assert!(list(&replay["resolution"]["mir"]["nodes"])
            .iter()
            .all(|n| n["kind"] != "reason" || n["form"] != "explicit"));
    } else {
        assert!(reconstructed.contains("by Lean "), "{reconstructed}");
    }
}

fn reason_order(r: &Value, expected: &[&str]) {
    let reasons: Vec<_> = text(&r["reconstructed"])
        .lines()
        .filter_map(|line| line.split_once("by ").map(|(_, why)| why.trim()))
        .collect();
    assert_eq!(reasons, expected, "{}", r["unit"]);
}

#[test]
fn checked_readings() {
    let mut worker = worker();
    let mut failed = Vec::new();
    for &(id, source, entries) in lean_inputs::VALID {
        let (class, reasons): (&str, &[&str]) = match id {
            "larger" => ("natural", &["adding one"]),
            "split" => ("natural", &["hlt", "hbc", "heq", "hbc"]),
            "step" => (
                "natural",
                &[
                    "nonnegativity of natural numbers",
                    "monotonicity of the successor",
                ],
            ),
            "strict" => ("natural", &["hab", "hbc"]),
            "successor" => ("natural", &["adding one", "reflexivity"]),
            "direct" => ("natural", &["transitivity"]),
            "refl" | "intro" | "function" => ("natural", &["reflexivity"]),
            "quoted" | "indented" => ("structured", &["Lean Eq.refl _"]),
            "wrapped" => ("natural", &["h"]),
            "predicate" | "cast" | "comprehension" => ("natural", &[]),
            "intersection" => ("natural", &["first conjunct h"]),
            "conjunction" => ("natural", &["conjunction ha hb"]),
            "tuple" => ("natural", &["conjunction h k"]),
            "nested_application" => ("structured", &["Lean Eq.symm ( Eq.symm h )"]),
            "calculation_terms" => ("structured", &["reflexivity", "Lean Eq.refl _"]),
            _ => panic!("unclassified fixture {id}"),
        };
        let result = from_lean(&mut worker, source, id, BUDGET);
        outcome(&result, id, source, "converted", class);
        let names: Vec<_> = entries.iter().map(|x| x.1).collect();
        endpoints(&result, &names, BUDGET);
        reason_order(&result, reasons);
        for (i, (kind, name, layout, constant)) in entries.iter().enumerate() {
            let low = &result["lowLevel"]["declarations"][i];
            assert_eq!(low["sourceKind"], *kind);
            assert_eq!(low["kind"], if *kind == "def" { "def" } else { "theorem" });
            let observed = list(&low["provenance"])
                .iter()
                .map(|p| text(&p["kind"]))
                .collect::<Vec<_>>()
                .join(" ");
            assert_eq!(observed, *layout);
            assert!(
                list(&low["bodyExpr"]["nodes"])
                    .iter()
                    .any(|n| n["kind"] == "const" && n["name"] == *constant),
                "{name}: {constant}"
            );
        }
        if matches!(
            id,
            "larger" | "step" | "direct" | "refl" | "intro" | "successor" | "function"
        ) {
            let decisions = list(&result["reading"]["decisions"]);
            for why in reasons {
                assert!(
                    decisions.iter().any(|d| d["candidate"] == *why
                        && d["class"] == "natural"
                        && d["fallback"].is_null()
                        && d["path"].is_string()),
                    "{id}: {decisions:?}"
                );
            }
            assert_eq!(list(&result["replay"]["derivations"]).len(), reasons.len());
        }
        if matches!(id, "split" | "step") {
            let declaration = &result["reading"]["declarations"][0];
            let locals: &[&str] = if id == "split" {
                &["hlt", "heq"]
            } else {
                &["ih"]
            };
            for name in locals {
                let binder = list(&declaration["bindings"])
                    .iter()
                    .find(|b| b["sourceName"] == *name)
                    .unwrap();
                let usage = list(&declaration["uses"])
                    .iter()
                    .find(|u| u["binder"] == binder["node"])
                    .unwrap();
                assert_eq!(usage["sourceName"], *name);
                let reason = list(&result["reading"]["decisions"])
                    .iter()
                    .find(|d| text(&d["original"]).split_whitespace().last() == Some(*name))
                    .unwrap();
                assert_eq!(reason["locals"], json!([usage]));
                assert_eq!(reason["class"], "natural");
                assert_eq!(
                    usage["path"],
                    if id == "step" {
                        format!("{}.argument", text(&reason["path"]))
                    } else {
                        text(&reason["path"]).to_owned()
                    }
                );
            }
        }
        if id == "split" {
            let uses: Vec<_> = list(&result["reading"]["decisions"])
                .iter()
                .filter(|d| d["original"] == "hbc")
                .collect();
            assert_eq!(uses.len(), 2);
            for usage in &uses {
                let arg = &usage["premises"][0];
                assert_eq!(arg["sourceName"], "hbc");
                assert_eq!(usage["path"], arg["path"]);
            }
            assert_ne!(uses[0]["path"], uses[1]["path"]);
        }
        if id == "direct" {
            let decl = &result["reading"]["declarations"][0];
            assert!(list(&decl["applications"])
                .iter()
                .any(|a| a["constant"] == "lt_of_le_of_lt"));
            for (name, i) in [("h", 1), ("k", 0)] {
                assert!(list(&decl["premises"])
                    .iter()
                    .any(|p| p["name"] == name && p["index"] == i));
            }
            let selected = list(&result["reading"]["decisions"][0]["premises"]);
            let operands = selected
                .iter()
                .map(|arg| text(&arg["sourceName"]))
                .collect::<Vec<_>>();
            assert_eq!(operands, ["h", "k"]);
            let trace = &result["replay"]["derivations"][0];
            let links = list(&trace["links"]);
            let root = &links[index(&trace["root"])];
            assert_eq!(root["rule"], "lt_of_le_of_lt");
            let args: Vec<_> = list(&root["inputs"])
                .iter()
                .map(|i| text(&links[index(i)]["term"]))
                .collect();
            assert_eq!(args, ["«h»", "«k»"]);
        }
        if class == "structured" {
            let expected = if id == "nested_application" {
                "reading.nested_application"
            } else {
                "reading.no_method"
            };
            assert!(
                list(&result["reading"]["decisions"])
                    .iter()
                    .any(|d| d["class"] == "structured" && d["fallback"] == expected),
                "{id}"
            );
        }
        println!("T03 lean {id} {class}");
        let lath = text(&result["reconstructed"]);
        let back = from_lath(&mut worker, lath, id, BUDGET);
        if back["status"] != "converted" || back["class"] != class {
            failed.push(format!(
                "{id}: {} {} {}",
                back["status"], back["class"], back["diagnostics"]
            ));
            continue;
        }
        outcome(&back, id, lath, "converted", class);
        endpoints(&back, &names, BUDGET);
        equivalent(
            &result["original"]["evidence"]["result"],
            &back["replay"]["second"]["result"],
        );
        println!("T03 regenerated {id} {class}");
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

fn selected(report: &Value, name: &str, offset: u64) {
    let reading = &report["reading"]["declarations"][0];
    let premises = list(&reading["premises"]);
    assert_eq!(premises.len(), 1, "{premises:?}");
    assert_eq!(premises[0]["name"], name);
    assert_eq!(premises[0]["index"], offset);
    assert!(list(&reading["bindings"])
        .iter()
        .any(|bind| bind["name"] == name
            && bind["node"] == premises[0]["binder"]
            && bind["premise"] == true));
}

#[test]
fn choices_and_limits() {
    let mut worker = worker();
    for (id, name, i) in [("left", "h", 1), ("right", "k", 0)] {
        let source = PICK.replace(":= h", &format!(":= {name}"));
        let r = from_lean(&mut worker, &source, id, BUDGET);
        outcome(&r, id, &source, "converted", "natural");
        endpoints(&r, &["pick"], BUDGET);
        selected(&r, name, i);
        reason_order(&r, &[name]);
        println!("T03 choice {id} {name} {i}");
    }
    let alternate = SYMM.replace("Eq.symm h", "Eq.symm k");
    for (id, source, budget, reason, proof, i) in [
        ("symmetry", SYMM, BUDGET, "symmetry", "h", 1),
        (
            "alternate",
            alternate.as_str(),
            BUDGET,
            "reversing equality k",
            "k",
            0,
        ),
        ("exhausted", SYMM, 0, "Lean Eq.symm h", "h", 1),
    ] {
        let class = if id != "exhausted" {
            "natural"
        } else {
            "structured"
        };
        let r = from_lean(&mut worker, source, id, budget);
        outcome(&r, id, source, "converted", class);
        endpoints(&r, &["reverseEq"], budget);
        selected(&r, proof, i);
        reason_order(&r, &[reason]);
        let decision = &r["reading"]["decisions"][0];
        assert_eq!(decision["original"], format!("Lean Eq.symm {proof}"));
        if class == "natural" {
            assert_eq!(decision["candidate"], reason);
            assert_eq!(decision["class"], "natural");
            assert!(r["reading"]["fallback"].is_null());
        } else {
            assert_eq!(r["reading"]["fallback"], "derive.exhausted");
        }
        println!("T03 choice {id} {class}");
    }
    let comments=doc!("-- Keep the two premise roles\nlemma bound (x y z : ℝ) (p : x ≤ y) (q : y < z) : x < z := by\n  exact lt_of_le_of_lt p q -- strict on the right");
    let r = from_lean(&mut worker, comments, "comments", BUDGET);
    outcome(&r, "comments", comments, "converted", "natural");
    endpoints(&r, &["bound"], BUDGET);
    reason_order(&r, &["transitivity"]);
    println!("T03 choice comments natural");
}

#[test]
fn changed_endpoints() {
    let mut worker = worker();
    for (id, text, class) in [
        ("same", PICK_LATH.to_string(), "natural"),
        (
            "explicit",
            PICK_LATH.replace("by h", "by Lean h"),
            "structured",
        ),
    ] {
        let r = compare(&mut worker, PICK, id, &text, BUDGET);
        outcome(&r, id, PICK, "converted", class);
        endpoints(&r, &["pick"], BUDGET);
        assert_eq!(r["reading"]["decisions"], json!([]));
        assert_eq!(r["reconstructed"], text);
        println!("T03 proposal {id} {class}");
    }
    let alt = PICK_LATH.replace("by h", "by k");
    let auto = PICK_LATH.replace("by h", "by automatic reasoning");
    let choose_k = PICK.replace(":= h", ":= k");
    let private = format!("private {PICK_LATH}");
    let double = doc!("theorem cancelEq (a b : ℕ) (h : a = b) : a = b := Eq.symm (Eq.symm h)");
    let pair = doc!("noncomputable def leftNat : ℕ := 0\nnoncomputable def rightNat : ℕ := 1");
    for (id, source, candidate, key) in [
        ("premise", PICK, alt.as_str(), "bodyExpr"),
        ("automatic", choose_k.as_str(), auto.as_str(), "bodyExpr"),
        (
            "nested",
            double,
            "theorem cancelEq\nlet a, b : ℕ\nassume h : a = b\nshow a = b\nproof\nby h\nend",
            "bodyExpr",
        ),
        (
            "tactic",
            doc!("theorem tacticEq (n : ℕ) : n = n := by rfl"),
            "theorem tacticEq\nlet n : ℕ\nshow n = n\nproof\nby reflexivity\nend",
            "bodyExpr",
        ),
        (
            "assumption",
            doc!("theorem claim (P Q : Prop) (h : P) (k : Q) : P := h"),
            "theorem claim\nlet P, Q : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby h\nend",
            "typeExpr",
        ),
        (
            "definition",
            doc!("noncomputable def bump (n : ℕ) : ℕ := n + 1"),
            "define bump(n : ℕ) : ℕ = n + 2",
            "bodyExpr",
        ),
        (
            "cast",
            doc!("noncomputable def lift (n : ℕ) : ℝ := (↑(n + 1) : ℝ)"),
            "define lift(n : ℕ) : ℝ = (↑n : ℝ) + 1",
            "bodyExpr",
        ),
        (
            "order",
            pair,
            "define rightNat : ℕ = 1\ndefine leftNat : ℕ = 0",
            "name",
        ),
        ("omission", pair, "define leftNat : ℕ = 0", "declarations"),
        ("visibility", PICK, private.as_str(), "visibility"),
    ] {
        let r = compare(&mut worker, source, id, candidate, BUDGET);
        outcome(&r, id, source, "mismatch", "unsupported");
        assert_eq!(r["reconstructed"], candidate);
        let mut last = 0;
        let left = accepted(&r["original"]["evidence"], &mut last);
        let right = checked(&r["replay"], candidate, BUDGET, &mut last);
        let a = &left["declarations"][0];
        let b = &right["declarations"][0];
        match key {
            "bodyExpr" => {
                assert!(same_term(a, b, "typeExpr"), "{id}");
                assert!(!same_term(a, b, "bodyExpr"), "{id}");
            }
            "typeExpr" => assert!(!same_term(a, b, "typeExpr")),
            "name" => assert_ne!(a["name"], b["name"]),
            "declarations" => assert_eq!(
                list(&left["declarations"]).len(),
                list(&right["declarations"]).len() + 1
            ),
            "visibility" => equivalent(left, right),
            _ => unreachable!(),
        }
        let reason = list(&r["diagnostics"]).last().unwrap();
        assert_eq!(text(&reason["path"]).split('.').next(), Some(key), "{id}");
        assert!(!excerpt(source, &reason["span"]).is_empty());
        println!("T03 proposal {id} mismatch {key}");
    }
    let candidate = format!("title \"Bounds\"\n{PICK_LATH}");
    let retained = compare(&mut worker, PICK, "title", &candidate, BUDGET);
    outcome(&retained, "title", PICK, "retained", "opaque");
    assert_eq!(
        retained["replay"]["diagnostics"][0]["code"],
        "conversion.unrepresented"
    );
    assert_eq!(
        excerpt(&candidate, &retained["replay"]["diagnostics"][0]["span"]).trim_end(),
        "title \"Bounds\""
    );
    println!("T03 proposal title retained");
}

fn marker(worker: &mut Worker) -> u64 {
    let record = lean_import::import(worker, lean_inputs::CONTROL, "marker");
    assert_eq!(record["status"], "imported");
    record["evidence"]["request"]["id"].as_u64().unwrap()
}

#[test]
fn failures() {
    let mut worker = worker();
    let start = marker(&mut worker);
    for (id, source) in lean_inputs::unsupported() {
        let r = from_lean(&mut worker, &source, id, BUDGET);
        outcome(&r, id, &source, "unsupported", "unsupported");
        assert_eq!(r["original"]["submitted"], false);
        assert!(r["original"]["evidence"].is_null());
        assert_eq!(r["diagnostics"][0]["code"], "conversion.unsupported");
        for key in ["lowLevel", "reading", "lath", "replay", "reconstructed"] {
            assert!(r[key].is_null());
        }
        println!("T03 inert {id} unsupported");
    }
    assert_eq!(marker(&mut worker), start + 1);
    println!("T03 failure zero_requests");
    for (id, source, expected) in [
        (
            "proof",
            doc!("theorem broken (n : ℕ) : n < n := by rfl"),
            "rejected",
        ),
        (
            "auxiliary",
            doc!("def t01Double (n : ℕ) : ℕ := n + n"),
            "audit_failed",
        ),
    ] {
        let r = from_lean(&mut worker, source, id, BUDGET);
        outcome(&r, id, source, "rejected", "unsupported");
        assert_eq!(r["original"]["evidence"]["result"]["status"], expected);
        assert!(r["reading"].is_null() && r["replay"].is_null());
        println!("T03 failure {id} {expected}");
    }
    let single =
        "import Mathlib.Data.Real.Basic\r\n-- α\r\ntheorem baseCase : True := True.intro -- kept";
    let mixed = format!(
        "{PICK}theorem baseCase : True := True.intro\nlemma post (P : Prop) (h : P) : P := h"
    );
    for (id, source, count) in [("opaque", single, 1), ("mixed", mixed.as_str(), 3)] {
        let r = from_lean(&mut worker, source, id, BUDGET);
        outcome(&r, id, source, "retained", "opaque");
        let original = accepted(&r["original"]["evidence"], &mut 0);
        assert_eq!(list(&original["declarations"]).len(), count);
        assert_eq!(list(&r["lowLevel"]["declarations"]).len(), count);
        inventories(original, &r["lowLevel"]["inventories"]);
        let issue = list(&r["diagnostics"]).last().unwrap();
        assert_eq!(issue["code"], "conversion.opaque");
        assert_eq!(
            excerpt(source, &issue["span"]),
            "theorem baseCase : True := True.intro"
        );
        assert!(r["lath"].is_null() && r["replay"].is_null());
        println!("T03 failure {id} retained");
    }
    worker.close();
    let r = from_lean(&mut worker, PICK, "closed", BUDGET);
    outcome(&r, "closed", PICK, "unavailable", "unsupported");
    assert_eq!(r["diagnostics"][0]["code"], "closed");
    assert!(r["original"]["evidence"].is_null() && r["replay"].is_null());
    println!("T03 failure closed unavailable");
}

fn retained_export(r: &Value, source: &str, id: &str, names: &[&str]) {
    outcome(r, id, source, "retained", "opaque");
    let original = &r["original"];
    assert_eq!(original["emission"]["code"], r["lean"]);
    assert_eq!(original["emission"]["names"], json!(names));
    let export = checked(original, source, BUDGET, &mut 0);
    inventories(export, &original["audit"]["inventories"]["first"]);
    let import = &r["import"];
    assert_eq!(import["status"], "unsupported");
    assert_eq!(import["source"], imported_source(r));
    assert_eq!(import["submitted"], false);
    assert!(import["evidence"].is_null());
    assert!(r["replay"].is_null());
    let issue = list(&r["diagnostics"]).last().unwrap();
    assert_eq!(issue["code"], "conversion.import");
    assert_eq!(issue["cause"], import["diagnostics"]);
    assert_eq!(issue["generated"], import["diagnostics"][0]["span"]);
    let origin = list(&original["emission"]["origins"])
        .iter()
        .find(|o| o["id"] == issue["origin"])
        .unwrap();
    assert_eq!(issue["span"], origin["source"]);
    assert!(!excerpt(source, &issue["span"]).is_empty());
}

#[test]
fn reverse() {
    let mut worker = worker();
    for (id, source, name) in [
        (
            "constant",
            "-- α preserved\r\ndefine zeroNat : ℕ = 0",
            "zeroNat",
        ),
        (
            "equality",
            "lemma again\nshow (0 : ℕ) = 0\nproof\nby Lean rfl\nend",
            "again",
        ),
    ] {
        let r = from_lath(&mut worker, source, id, BUDGET);
        outcome(&r, id, source, "converted", "natural");
        endpoints(&r, &[name], BUDGET);
        if id == "equality" {
            reason_order(&r, &["reflexivity"]);
        }
        println!("T03 lath {id} natural");
    }
    for (id, source, code) in [
        (
            "private",
            "private define zeroNat : ℕ = 0",
            "conversion.visibility",
        ),
        (
            "title",
            "title \"Bounds\"\ndefine zeroNat : ℕ = 0",
            "conversion.unrepresented",
        ),
    ] {
        let r = from_lath(&mut worker, source, id, BUDGET);
        outcome(&r, id, source, "retained", "opaque");
        assert_eq!(r["diagnostics"][0]["code"], code);
        assert!(r["replay"].is_null());
        if id == "private" {
            let mut last = 0;
            let export = checked(&r["original"], source, BUDGET, &mut last);
            let import = accepted(&r["import"]["evidence"], &mut last);
            equivalent(export, import);
        } else {
            assert!(r["import"].is_null() && r["lean"].is_null());
        }
        println!("T03 lath {id} retained {code}");
    }
    for case in explicit_inputs::cases() {
        let r = from_lath(&mut worker, &case.source, case.id, BUDGET);
        match case.id {
            "larger" | "split_bound" | "step_bound" | "strict_bound" | "successor" => {
                outcome(&r, case.id, &case.source, "converted", "natural");
                endpoints(&r, case.names, BUDGET);
                println!("T03 lath {} natural", case.id);
            }
            "logic" | "sets" | "witnesses" | "algebra" | "alternate_choice" => {
                retained_export(&r, &case.source, case.id, case.names);
                println!("T03 lath {} retained conversion.import", case.id);
            }
            _ => panic!("unclassified fixture {}", case.id),
        }
    }
    for (id, source, code) in explicit_inputs::controls() {
        let state = match code {
            "proof.hole" | "proof.incomplete_dependency" => "incomplete",
            _ => "rejected",
        };
        let r = from_lath(&mut worker, &source, id, BUDGET);
        outcome(&r, id, &source, state, "unsupported");
        assert_eq!(r["original"]["state"], state);
        assert_eq!(r["original"]["verified"], false);
        assert!(
            list(&r["diagnostics"]).iter().any(|d| d["code"] == code),
            "{id}: {}",
            r["diagnostics"]
        );
        assert!(r["import"].is_null() && r["replay"].is_null());
        println!("T03 lath {id} {state}");
    }
}

#[test]
fn shadowed_library_name() {
    let mut worker = worker();
    let source="theorem conflict\nlet Eq : ℕ\nlet x : ℕ\nlet y : ℕ\nassume h : x = y\nshow y = x\nproof\nby Lean Eq.symm h\nend";
    let r = from_lath(&mut worker, source, "shadow", BUDGET);
    outcome(&r, "shadow", source, "retained", "opaque");
    checked(&r["original"], source, BUDGET, &mut 0);
    assert!(text(&r["lean"]).contains("_root_.Eq.symm"));
    assert!(r["import"].is_null() && r["replay"].is_null());
    assert_eq!(
        list(&r["diagnostics"]).last().unwrap()["code"],
        "conversion.presentation"
    );
    println!("T03 lath shadow retained conversion.presentation");
}

#[test]
fn foundational_methods() {
    method_pairs(0, &[(0, 3), (3, 4), (4, 6), (6, 7)]);
}

#[test]
fn rearrangement_methods() {
    method_pairs(7, &[(7, 14)]);
}

#[test]
fn arithmetic_methods() {
    method_pairs(14, &[(14, 21)]);
}

#[test]
fn order_methods() {
    method_pairs(21, &[(21, 24), (24, 28)]);
}

#[test]
fn sign_methods() {
    method_pairs(28, &[(28, 35)]);
}

#[test]
fn embedding_methods() {
    method_pairs(35, &[(35, 38), (38, 42)]);
}

fn method_pairs(offset: usize, batches: &[(usize, usize)]) {
    // The Python manifest independently checks the handwritten material on
    // both sides. Batch only by global theorem name to amortize Lean imports.
    let fixtures: Vec<Value> = serde_json::from_str(include_str!("common/readings.json")).unwrap();
    assert_eq!(fixtures.len(), 42);
    let mut worker = worker();
    let mut failures = Vec::new();
    for (i, case) in fixtures.iter().enumerate().skip(offset).take(7) {
        let source = format!("import Mathlib.Data.Real.Basic\n\n{}", text(&case["lean"]));
        match lean_import::inspect(&source) {
            Ok(items) => {
                assert_eq!(items.as_array().unwrap().len(), 1);
                println!("T03 preflight {i} admitted");
            }
            Err(e) => failures.push(format!(
                "{i} {} preflight: {} at {}",
                case["method"], e.message, e.offset
            )),
        }
    }
    // Keep composition and normalization separate from direct applications
    // so an unsuccessful reconstruction cannot obscure another reading.
    for &(start, end) in batches {
        let mut lean = String::from("import Mathlib.Data.Real.Basic\n");
        let mut lath = String::new();
        let names: Vec<_> = (start..end).map(|i| format!("catalog{i}")).collect();
        let names: Vec<_> = names.iter().map(String::as_str).collect();
        for (name, f) in names.iter().zip(&fixtures[start..end]) {
            for (document, key) in [(&mut lean, "lean"), (&mut lath, "lath")] {
                let source = text(&f[key]);
                assert_eq!(source.matches("theorem result").count(), 1);
                document.push('\n');
                document.push_str(&source.replace("theorem result", &format!("theorem {name}")));
            }
        }
        let mut reference = Value::Null;
        for (direction, source) in [("lean", &lean), ("lath", &lath)] {
            let unit = format!("Catalog{start}");
            let mut r = if direction == "lean" {
                from_lean(&mut worker, source, &unit, BUDGET)
            } else {
                from_lath(&mut worker, source, &unit, BUDGET)
            };
            let expected = "natural";
            if r["status"] != "converted" || r["class"] != expected {
                for (n, name) in names.iter().enumerate() {
                    failures.push(format!(
                        "{direction} {name}: {} {} {} {}",
                        r["status"], r["class"], r["reading"]["decisions"][n], r["diagnostics"]
                    ));
                }
                continue;
            }
            outcome(&r, &unit, source, "converted", expected);
            endpoints(&r, &names, BUDGET);
            if direction == "lean" {
                reference = r["original"]["evidence"]["result"].take();
            } else {
                // The other direction started from an independently written
                // manuscript. Require the same proof and closure across pairs.
                equivalent(&reference, &r["original"]["first"]["result"]);
            }
            let decisions = list(&r["reading"]["decisions"]);
            assert_eq!(decisions.len(), names.len());
            for (n, (name, d)) in names.iter().zip(decisions).enumerate() {
                let i = n + start;
                let method = &fixtures[i]["method"];
                assert_eq!(d["declaration"], *name);
                assert_eq!(d["class"], expected, "{i} {d}");
                assert_eq!(d["candidate"], *method, "{direction} {i}");
                assert!(d["fallback"].is_null());
                let proof = &r["replay"]["derivations"][n];
                assert!(!list(&proof["links"]).is_empty());
                println!("T03 method {i} {direction} {expected} {}", text(method));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn guided_readings() {
    let mut worker = worker();
    let guided = include_str!("../../../examples/semantic/larger.lath");
    let r = compare(
        &mut worker,
        lean_inputs::LARGER,
        "different_route",
        guided,
        BUDGET,
    );
    outcome(
        &r,
        "different_route",
        lean_inputs::LARGER,
        "mismatch",
        "unsupported",
    );
    let mut last = 0;
    let original = accepted(&r["original"]["evidence"], &mut last);
    let attempted = checked(&r["replay"], guided, BUDGET, &mut last);
    let a = &original["declarations"][0];
    let b = &attempted["declarations"][0];
    assert!(same_term(a, b, "typeExpr"));
    assert!(!same_term(a, b, "bodyExpr"));
    for (root, constant) in [
        (a, "lt_add_one"),
        (b, "lt_add_of_pos_right"),
        (b, "zero_lt_one"),
    ] {
        assert!(
            list(&root["dependencies"]).contains(&json!(constant)),
            "{constant}"
        );
    }
    let reason = list(&r["diagnostics"]).last().unwrap();
    assert!(text(&reason["path"]).starts_with("bodyExpr"));
    println!("T03 guided different_route mismatch");
    let r = from_lath(&mut worker, guided, "larger", BUDGET);
    outcome(&r, "larger", guided, "converted", "natural");
    endpoints(&r, &["larger"], BUDGET);
    println!("T03 guided larger natural");
}

#[test]
fn mathematical_reasoning() {
    let mut worker = worker();
    let source = include_str!("../../../examples/semantic/reasoning.lath");
    let names = &["square", "expand_square", "ordered", "increase", "binomial"];
    let r = from_lath(&mut worker, source, "reasoning", BUDGET);
    if r["status"] != "converted" || r["class"] != "natural" {
        for d in list(&r["reading"]["decisions"]) {
            eprintln!(
                "{} {} {} {}",
                d["declaration"],
                d["class"],
                d["fallback"],
                text(&d["candidate"]).chars().take(80).collect::<String>()
            );
        }
        panic!(
            "replay: {} failure: {}",
            r["diagnostics"], r["reading"]["failure"]
        );
    }
    outcome(&r, "reasoning", source, "converted", "natural");
    endpoints(&r, names, BUDGET);
    println!("T03 guided reasoning natural");
}

#[test]
fn compare_named_choice() {
    let mut worker = worker();
    let lean = include_str!("../../../docs/milestones/NamedPremises.lean");
    let lath = include_str!("../../../docs/milestones/NamedPremises.lath");
    for (id, before, after, index) in [
        ("first", "by symmetry", "by reversing equality k", 0),
        ("second", "by reversing equality k", "by symmetry", 1),
        (
            "named",
            "by reversing equality k",
            "by reversing equality h",
            1,
        ),
        (
            "local",
            "by reversing equality saved",
            "by reversing equality k",
            2,
        ),
    ] {
        assert_eq!(lath.matches(before).count(), 1);
        let candidate = lath.replace(before, after);
        let r = compare(&mut worker, lean, id, &candidate, BUDGET);
        outcome(&r, id, lean, "mismatch", "unsupported");
        assert_eq!(r["reconstructed"], candidate);
        let mut last = 0;
        let original = accepted(&r["original"]["evidence"], &mut last);
        let replay = checked(&r["replay"], &candidate, BUDGET, &mut last);
        let left = list(&original["declarations"]);
        let right = list(&replay["declarations"]);
        assert_eq!((left.len(), right.len()), (3, 3));
        for (i, (a, b)) in left.iter().zip(right).enumerate() {
            assert_eq!(a["name"], b["name"]);
            assert!(same_term(a, b, "typeExpr"));
            assert_eq!(same_term(a, b, "bodyExpr"), i != index);
        }
        let mismatch = list(&r["diagnostics"]).last().unwrap();
        assert!(text(&mismatch["path"]).starts_with("bodyExpr."));
        assert!(!excerpt(lean, &mismatch["span"]).is_empty());
        println!("T03 named {id} mismatch bodyExpr");
    }
}

#[test]
fn selective_fallback() {
    let mut worker = worker();
    let source = format!(
        "{SYMM}theorem otherEq (a b c : ℕ) (h k : a = b) (t : b = c) : a = c := Eq.trans k t\n"
    );
    let r = from_lean(&mut worker, &source, "selective", BUDGET);
    outcome(&r, "selective", &source, "converted", "structured");
    endpoints(&r, &["reverseEq", "otherEq"], BUDGET);
    reason_order(&r, &["symmetry", "Lean Eq.trans k t"]);
    let reading = &r["reading"];
    assert_eq!(reading["fallback"], "correspondence.mismatch");
    assert_eq!(reading["failure"]["index"], 1);
    let choices = list(&reading["decisions"]);
    assert_eq!(choices.len(), 2);
    for (i, (name, class)) in [("h", "natural"), ("k", "structured")]
        .into_iter()
        .enumerate()
    {
        assert_eq!(choices[i]["candidate"], ["symmetry", "transitivity"][i]);
        assert_eq!(choices[i]["class"], class);
        assert_eq!(choices[i]["premises"][0]["sourceName"], name);
    }
    assert!(choices[0]["fallback"].is_null());
    assert_eq!(choices[1]["fallback"], reading["fallback"]);
    println!("T03 proposal selective structured");
}

#[test]
fn semantic_examples() {
    let mut worker = worker();
    let methods = include_str!("../../../examples/semantic/methods.lath");
    let explicit = include_str!("../../../examples/semantic/methods.lean");
    let names = ["nextValue", "next_below_limit"];
    let forward = from_lean(&mut worker, explicit, "methods", BUDGET);
    outcome(&forward, "methods", explicit, "converted", "natural");
    endpoints(&forward, &names, BUDGET);
    let reasons = ["reflexivity", "congruence", "symmetry", "transitivity"];
    reason_order(&forward, &reasons);
    let source = &forward["original"]["evidence"]["result"];
    println!("T03 example methods lean");
    let proposed = compare(&mut worker, explicit, "methods", methods, BUDGET);
    outcome(&proposed, "methods", explicit, "converted", "natural");
    endpoints(&proposed, &names, BUDGET);
    equivalent(source, &proposed["replay"]["second"]["result"]);
    println!("T03 example methods compared");
    for (id, lath, declarations) in [
        ("methods", methods, &names[..]),
        ("recovered", text(&forward["reconstructed"]), &names[..]),
        (
            "clearly",
            include_str!("../../../examples/semantic/clearly.lath"),
            &["larger"][..],
        ),
        (
            "maps",
            include_str!("../../../examples/semantic/maps.lath"),
            &["embed", "reflect"][..],
        ),
    ] {
        let r = from_lath(&mut worker, lath, id, BUDGET);
        outcome(&r, id, lath, "converted", "natural");
        endpoints(&r, declarations, BUDGET);
        match id {
            "methods" | "recovered" => {
                equivalent(source, &r["replay"]["second"]["result"]);
                reason_order(&r, &reasons);
            }
            "maps" => reason_order(
                &r,
                &[
                    "order preservation under the natural embedding",
                    "order reflection under the natural embedding",
                ],
            ),
            "clearly" => reason_order(&r, &["adding one"]),
            _ => unreachable!(),
        }
        println!("T03 example {id} lath");
    }
}

// The five canonical examples differ from the shorter legacy fixtures.
// Check each exact file against its independent Lean companion.
#[test]
fn canonical_examples() {
    let mut worker = worker();
    for (id, lath, lean, names) in [
        (
            "larger",
            include_str!("../../../examples/larger.lath"),
            lean_inputs::LARGER,
            &["larger"][..],
        ),
        (
            "split_bound",
            include_str!("../../../examples/split_bound.lath"),
            lean_inputs::SPLIT,
            &["split_bound"][..],
        ),
        (
            "step_bound",
            include_str!("../../../examples/step_bound.lath"),
            lean_inputs::STEP,
            &["step_bound"][..],
        ),
        (
            "strict_bound",
            include_str!("../../../examples/strict_bound.lath"),
            lean_inputs::STRICT,
            &["strict_bound"][..],
        ),
        (
            "successor",
            include_str!("../../../examples/successor.lath"),
            lean_inputs::SUCCESSOR,
            &["bump", "bump_larger"][..],
        ),
    ] {
        let reference = lean_import::import(&mut worker, lean, id);
        let mut last = 0;
        let source = accepted(&reference["evidence"], &mut last);
        let result = from_lath(&mut worker, lath, id, BUDGET);
        outcome(&result, id, lath, "converted", "natural");
        endpoints(&result, names, BUDGET);
        assert!(
            result["original"]["baseline"]["original"]["request"]["id"]
                .as_u64()
                .unwrap()
                > last
        );
        equivalent(source, &result["replay"]["second"]["result"]);
        println!("T03 canonical {id} natural");
    }
}

#[test]
fn logic_reference() {
    const LEAN: &str = include_str!("../examples/derive/logic.lean");
    const LATH: &str = include_str!("../examples/derive/logic.lath");
    const HEADER: &str = "import Mathlib.Data.Real.Basic\n\n";
    let names = [
        "autoExchangeConjuncts",
        "autoBothDirections",
        "autoExchangeAlternatives",
        "autoConcludeByCases",
        "autoContraposition",
        "autoContradiction",
        "autoEliminateFalse",
        "autoIntroduceDoubleNegation",
        "autoEliminateDoubleNegation",
    ];
    let mut worker = worker();
    let before = marker(&mut worker);
    let imported = format!("{HEADER}{LEAN}");
    for (id, input) in [("bare", LEAN), ("wrapped", imported.as_str())] {
        let r = from_lean(&mut worker, input, id, BUDGET);
        outcome(&r, id, input, "unsupported", "unsupported");
        assert_eq!(r["original"]["submitted"], false);
        assert_eq!(r["diagnostics"][0]["code"], "conversion.unsupported");
        println!("T03 reference {id} unsupported");
    }
    assert_eq!(marker(&mut worker), before + 1);
    let r = from_lath(&mut worker, LATH, "logic", BUDGET);
    retained_export(&r, LATH, "logic", &names);
    println!("T03 reference logic retained");
    let mut failures = Vec::new();
    for (i, name) in names.iter().enumerate() {
        let part = |s: &str| {
            let start = s.find(&format!("theorem {name}")).unwrap();
            let end = names
                .get(i + 1)
                .map_or(s.len(), |next| s.find(&format!("theorem {next}")).unwrap());
            s[start..end].to_owned()
        };
        let lean = format!("{HEADER}{}", part(LEAN));
        let lath = part(LATH);
        let mut reference = Value::Null;
        for (side, source) in [("lean", &lean), ("lath", &lath)] {
            let report = if side == "lean" {
                from_lean(&mut worker, source, name, BUDGET)
            } else {
                from_lath(&mut worker, source, name, BUDGET)
            };
            let (status, class) = match i {
                1 | 5 | 6 => ("converted", "natural"),
                _ if side == "lean" => ("unsupported", "unsupported"),
                _ => ("retained", "opaque"),
            };
            if report["status"] != status || report["class"] != class {
                failures.push(format!(
                    "{name} {side}: {} {} {}",
                    report["status"], report["class"], report["diagnostics"]
                ));
                continue;
            }
            outcome(&report, name, source, status, class);
            match status {
                "converted" => {
                    endpoints(&report, &[name], BUDGET);
                    let phrase = match i {
                        1 => "automatic reasoning",
                        5 => "contradiction no yes",
                        6 => "falsity impossible",
                        _ => unreachable!(),
                    };
                    reason_order(&report, &[phrase]);
                    if side == "lean" {
                        reference = report["original"]["evidence"]["result"].clone();
                    } else {
                        equivalent(&reference, &report["original"]["first"]["result"]);
                    }
                }
                "retained" => retained_export(&report, source, name, &[name]),
                "unsupported" => assert_eq!(report["original"]["submitted"], false),
                _ => unreachable!(),
            }
            println!("T03 reference {name} {side} {status} {class}");
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn branch_and_explicit() {
    let mut worker = worker();
    let twice=doc!("theorem twice (a b : ℝ) (hab : a ≤ b) : a ≤ b := by\n  rcases lt_or_eq_of_le hab with hlt | heq\n  · exact hab\n  · exact hab");
    let r = from_lean(&mut worker, twice, "twice", BUDGET);
    outcome(&r, "twice", twice, "converted", "natural");
    endpoints(&r, &["twice"], BUDGET);
    let reading = &r["reading"];
    let body = &r["lowLevel"]["declarations"][0]["bodyExpr"];
    let decisions = list(&reading["decisions"]);
    assert_eq!(decisions.len(), 2);
    assert_eq!(list(&reading["declarations"][0]["premises"]).len(), 3);
    for (d, branch) in decisions.iter().zip(["hlt", "heq"]) {
        assert_eq!(d["original"], "hab");
        let path = text(&d["path"]);
        let (_, scope) = occurrence(body, path);
        let binder = *scope.last().unwrap();
        assert_eq!(body["nodes"][binder]["name"], branch);
        assert_eq!(d["premises"][0]["sourceName"], "hab");
        assert_eq!(d["premises"][0]["path"], path);
        assert_eq!(d["class"], "natural");
    }
    println!("T03 branch twice natural");
    let source = include_str!("../../../examples/semantic/methods.lean");
    let r = from_lean(&mut worker, source, "explicit_methods", 0);
    outcome(&r, "explicit_methods", source, "converted", "structured");
    endpoints(&r, &["nextValue", "next_below_limit"], 0);
    reason_order(
        &r,
        &[
            "Lean rfl",
            "Lean congr ( congrArg Add.add sameInput ) ( rfl )",
            "Lean Eq.symm totalValue",
            "Lean lt_of_le_of_lt upperBound margin",
        ],
    );
    assert_eq!(r["reading"]["fallback"], "derive.exhausted");
    println!("T03 branch explicit_methods structured");
}
