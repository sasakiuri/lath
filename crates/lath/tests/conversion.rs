//! Public T02 controls. Start from handwritten source, not a saved verdict.
#![cfg(all(feature = "qualification", target_os = "linux"))]

#[path = "common/explicit_inputs.rs"]
mod explicit_inputs;
#[macro_use]
#[path = "common/lean_inputs.rs"]
mod lean_inputs;

use lath_preview::{
    conversion::{compare, from_lath, from_lean, recover},
    lean_import::{import, inspect},
    worker::Worker,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::time::Duration;

const PICK: &str = doc!("theorem pick (P : Prop) (h k : P) : P := h");
const PICK_LATH: &str =
    "theorem pick\nlet P : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby h\nend\n";
const REVERSE: &str = doc!("theorem reverseEq (a b : ℕ) (h : a = b) : b = a := Eq.symm h");
const OPAQUE: &str = "import Mathlib.Data.Real.Basic\r\n-- π, #eval, and two spaces  \r\ntheorem baseCase : True := True.intro -- preserved α";
const DIRECT: &str = "import Mathlib.Data.Real.Basic\n\n-- Keep the order of the hypotheses.\nlemma bound\n    (x y z : ℝ)\n    (p : x ≤ y) (q : y < z) :\n    x < z := by\n  exact lt_of_le_of_lt p q -- strict on the right\n";

fn worker() -> Worker {
    Worker::start(Duration::from_secs(180)).expect("pinned Lean process")
}

fn digest(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        write!(&mut hex, "{byte:02x}").unwrap();
    }
    hex
}

fn rows(value: &Value) -> &[Value] {
    value.as_array().expect("required evidence array")
}

fn excerpt<'a>(source: &'a str, span: &Value) -> &'a str {
    let [a, b]: [usize; 2] = serde_json::from_value(span.clone()).expect("byte span");
    &source[a..b]
}

fn envelope(report: &Value, source: &str, unit: &str, status: &str) {
    assert_eq!(report["version"], 1);
    assert_eq!(report["unit"], unit);
    assert_eq!(report["source"], source);
    assert_eq!(report["revision"], digest(source.as_bytes()));
    assert_eq!(recover(report).unwrap().as_bytes(), source.as_bytes());
    let env = &report["environment"];
    assert_eq!(env["lean"], include_str!("../../../lean-toolchain").trim());
    assert_eq!(env["protocol"], 2);
    assert_eq!(env["mathlib"], "c44e0c8ee63ca166450922a373c7409c5d26b00b");
    assert_eq!(
        env["manifest"],
        digest(include_bytes!("../../../lake-manifest.json"))
    );
    assert_eq!(
        env["adapter"],
        digest(include_bytes!("../../../backends/lean/Main.lean"))
    );
    assert_eq!(
        env["search"],
        digest(include_bytes!("../../../backends/lean/Search.lean"))
    );
    assert_eq!(
        report["status"], status,
        "{unit}: {}",
        report["diagnostics"]
    );
    assert_eq!(report["fidelity"]["bytes"], "archived");
    assert_eq!(report["fidelity"]["comments"], "archived");
    let credit = status == "converted";
    assert_eq!(
        report["fidelity"]["naturalWording"],
        credit && report["class"] == "natural"
    );
    assert_eq!(
        report["fidelity"]["proofStructure"],
        if credit { "checked" } else { "unchecked" }
    );
    assert_eq!(report["converted"], credit, "{unit}");
    assert_eq!(report["verified"], credit, "{unit}");
    let diagnostics = rows(&report["diagnostics"]);
    if credit {
        // Preserve any warnings from the original declaration (for instance
        // the unused alternative premise in pick). No error can earn credit.
        assert_eq!(report["diagnostics"], report["original"]["diagnostics"]);
        for message in diagnostics {
            assert_eq!(message["code"], "conversion.lean");
            assert!(matches!(
                message["severity"].as_str(),
                Some("warning" | "information")
            ));
        }
        assert!(matches!(
            report["class"].as_str(),
            Some("natural" | "structured")
        ));
        assert_eq!(report["dependsOnRetainedSource"], false);
        assert!(!report["lath"].as_str().unwrap().is_empty());
        assert_eq!(report["lowLevel"]["version"], 1);
    } else {
        assert!(!diagnostics.is_empty(), "{unit}");
    }
}

// Independent ordered tree digest. Alpha-renaming and DAG sharing are
// immaterial. Preserve every implicit argument and every instance marker.
fn core(root: &Value, field: &str) -> String {
    let graph = &root[field];
    let instances = rows(&root["instances"][field]);
    let mut keys: Vec<String> = Vec::new();
    for (i, node) in rows(&graph["nodes"]).iter().enumerate() {
        let mut node = node.clone();
        let edges: &[&str] = match node["kind"].as_str().unwrap() {
            "lambda" | "forall" => &["domain", "body"],
            "let" => &["type", "value", "body"],
            "app" => &["function", "argument"],
            "proj" => &["structure"],
            _ => &[],
        };
        if matches!(node["kind"].as_str(), Some("lambda" | "forall" | "let")) {
            node.as_object_mut().unwrap().remove("name").unwrap();
        }
        for &edge in edges {
            node[edge] = json!(keys[node[edge].as_u64().unwrap() as usize]);
        }
        let term = (instances.contains(&json!(i)), node);
        keys.push(digest(&serde_json::to_vec(&term).unwrap()));
    }
    keys[graph["root"].as_u64().unwrap() as usize].clone()
}

fn equivalent(a: &Value, b: &Value) {
    for key in ["axioms", "unapproved", "auxiliaries", "closure"] {
        assert!(a.get(key).is_some() && a[key] == b[key], "{key}");
    }
    for key in ["declarations", "auxiliaryEvidence"] {
        let (left, right) = (rows(&a[key]), rows(&b[key]));
        assert_eq!(left.len(), right.len());
        for (x, y) in left.iter().zip(right) {
            for field in [
                "name",
                "kind",
                "levelParams",
                "owner",
                "imports",
                "axioms",
                "dependencies",
            ] {
                assert_eq!(x[field], y[field], "{} {field}", x["name"]);
            }
            for field in ["typeExpr", "bodyExpr"] {
                assert_eq!(core(x, field), core(y, field), "{} {field}", x["name"]);
            }
        }
    }
}

fn exchange(item: &Value, previous: &mut u64) {
    let req = &item["request"];
    let id = req["id"].as_u64().unwrap();
    assert!(id > *previous);
    *previous = id;
    assert_eq!(req["params"]["closure"], 1);
    assert_eq!(item["result"]["status"], "accepted");
    assert!(!rows(&item["result"]["closure"]).is_empty());
}

fn replay<'a>(r: &'a Value, previous: &mut u64) -> &'a Value {
    assert_eq!(r["verified"], true, "{}", r["diagnostics"]);
    assert_eq!(r["state"], "verified");
    assert_eq!(r["audit"]["audited"], true);
    assert_eq!(r["audit"]["comparison"]["corresponds"], true);
    for part in [
        &r["baseline"]["original"],
        &r["baseline"]["resolved"],
        &r["first"],
        &r["second"],
    ] {
        exchange(part, previous);
    }
    let params = &r["first"]["request"]["params"];
    assert_eq!(params["code"], r["emission"]["code"]);
    assert_eq!(params["names"], r["emission"]["names"]);
    assert_eq!(params, &r["second"]["request"]["params"]);
    let a = &r["first"]["result"];
    let b = &r["second"]["result"];
    assert_eq!(a.as_object().unwrap().len(), b.as_object().unwrap().len());
    for (key, val) in a.as_object().unwrap() {
        assert!(key == "timingsNs" || b.get(key) == Some(val), "{key}");
    }
    a
}

fn linked(report: &Value, original: &Value, previous: &mut u64, names: &[&str]) {
    let roots = rows(&original["declarations"]);
    let low = rows(&report["lowLevel"]["declarations"]);
    assert_eq!(roots.len(), names.len());
    assert_eq!(low.len(), names.len());
    for ((root, row), name) in roots.iter().zip(low).zip(names) {
        assert_eq!(row["name"], *name);
        for key in [
            "kind",
            "name",
            "typeExpr",
            "bodyExpr",
            "instances",
            "dependencies",
            "axioms",
        ] {
            assert!(
                root.get(key).is_some() && row[key] == root[key],
                "{name} {key}"
            );
        }
    }
    assert_eq!(
        report["lowLevel"]["auxiliaryEvidence"],
        original["auxiliaryEvidence"]
    );
    assert_eq!(
        report["lowLevel"]["inventories"],
        report["replay"]["audit"]["inventories"]["first"]
    );
    equivalent(original, replay(&report["replay"], previous));
}

fn lean_conversion(r: &Value, source: &str, id: &str, class: &str, names: &[&str]) {
    envelope(r, source, id, "converted");
    assert_eq!(r["class"], class, "{id}: {}", r["lath"]);
    let input = &r["original"];
    assert_eq!(input["status"], "imported");
    assert_eq!(input["verified"], false);
    for field in ["source", "revision", "unit", "environment"] {
        assert_eq!(input[field], r[field], "{id} {field}");
    }
    let mut previous = 0;
    exchange(&input["evidence"], &mut previous);
    linked(r, &input["evidence"]["result"], &mut previous, names);
    assert_eq!(
        r["replay"]["revision"],
        digest(r["lath"].as_str().unwrap().as_bytes())
    );
    let inspected = rows(&input["declarations"]);
    assert_eq!(inspected.len(), names.len());
    for (decl, row) in inspected.iter().zip(rows(&r["lowLevel"]["declarations"])) {
        assert_eq!(row["sourceKind"], decl["kind"]);
        for field in ["name", "span", "typeSpan", "bodySpan", "provenance"] {
            assert_eq!(row[field], decl[field], "{id} {field}");
        }
        assert_eq!(excerpt(source, &row["span"]), decl["source"]);
        assert_eq!(excerpt(source, &row["bodySpan"]), decl["body"]);
        for origin in rows(&row["provenance"]) {
            assert_eq!(excerpt(source, &origin["span"]), origin["source"]);
        }
    }
}

#[test]
fn lean_inventory() {
    let mut worker = worker();
    for &(id, source, entries) in lean_inputs::VALID {
        let class = match id {
            "larger" | "step" | "successor" | "direct" | "refl" | "quoted" | "indented"
            | "intro" | "nested_application" | "calculation_terms" | "function" => "structured",
            "strict" | "split" | "wrapped" | "predicate" | "cast" | "comprehension"
            | "intersection" | "conjunction" | "tuple" => "natural",
            _ => panic!("unclassified input {id}"),
        };
        let report = from_lean(&mut worker, source, id);
        let names: Vec<_> = entries.iter().map(|e| e.1).collect();
        lean_conversion(&report, source, id, class, &names);
        for (declaration, &(kind, _, layout, constant)) in rows(&report["original"]["declarations"])
            .iter()
            .zip(entries)
        {
            assert_eq!(declaration["kind"], kind);
            let forms: Vec<_> = rows(&declaration["provenance"])
                .iter()
                .map(|p| p["kind"].as_str().unwrap())
                .collect();
            assert_eq!(forms.join(" "), layout);
            let root = rows(&report["lowLevel"]["declarations"])
                .iter()
                .find(|r| r["name"] == declaration["name"])
                .unwrap();
            assert!(
                rows(&root["bodyExpr"]["nodes"])
                    .iter()
                    .any(|n| n["kind"] == "const" && n["name"] == constant),
                "{id} {constant}"
            );
        }
        if id == "nested_application" {
            let term = report["lath"]
                .as_str()
                .unwrap()
                .split_once("by Lean ")
                .unwrap()
                .1
                .split_once("\nend")
                .unwrap()
                .0;
            assert_eq!(term.replace(' ', ""), "Eq.symm(Eq.symmh)");
            assert_eq!(
                report["lowLevel"]["declarations"][0]["layout"]["steps"][0]["words"],
                json!(["Eq.symm", "(", "Eq.symm", "h", ")"])
            );
        }
        println!("T02 lean {id} {class}");
    }
}

fn premise(report: &Value) -> u64 {
    let proof = &report["lowLevel"]["declarations"][0]["bodyExpr"];
    let nodes = rows(&proof["nodes"]);
    let mut term = &nodes[proof["root"].as_u64().unwrap() as usize];
    for name in ["P", "h", "k"] {
        assert_eq!(term["kind"], "lambda");
        assert_eq!(term["name"], name);
        term = &nodes[term["body"].as_u64().unwrap() as usize];
    }
    assert_eq!(term["kind"], "bvar");
    term["index"].as_u64().unwrap()
}

#[test]
fn representation_and_archives() {
    let mut worker = worker();
    for (name, proof, index) in [("left", "h", 1), ("right", "k", 0)] {
        let source = PICK.replace(":= h", &format!(":= {proof}"));
        let report = from_lean(&mut worker, &source, name);
        lean_conversion(&report, &source, name, "natural", &["pick"]);
        assert_eq!(premise(&report), index);
        assert!(report["lath"]
            .as_str()
            .unwrap()
            .lines()
            .any(|l| l.trim() == format!("by {proof}")));
        println!("T02 premise {name} {index}");
    }
    let report = from_lean(&mut worker, DIRECT, "comments");
    lean_conversion(&report, DIRECT, "comments", "structured", &["bound"]);
    assert!(!report["original"]["evidence"]["request"]["params"]["code"]
        .as_str()
        .unwrap()
        .contains("Keep the order"));
    println!("T02 comments structured");

    let report = from_lean(&mut worker, REVERSE, "reverse");
    lean_conversion(&report, REVERSE, "reverse", "structured", &["reverseEq"]);
    assert!(report["lath"]
        .as_str()
        .unwrap()
        .contains("by Lean Eq.symm h"));
    let decl = &report["lowLevel"]["declarations"][0];
    assert!(rows(&decl["dependencies"]).contains(&json!("Eq.symm")));
    assert_eq!(decl["layout"]["steps"][0]["words"], json!(["Eq.symm", "h"]));
    assert_eq!(decl["layout"]["parameters"][0]["names"], json!(["a", "b"]));
    assert_eq!(
        decl["layout"]["parameters"][1]["domain"],
        json!(["a", "=", "b"])
    );
    assert!(rows(&decl["bodyExpr"]["nodes"])
        .iter()
        .any(|n| n["kind"] == "app"));
    println!("T02 reverse structured");

    let mixed = format!(
        "{PICK}theorem baseCase : True := True.intro\nlemma post (P : Prop) (h : P) : P := h"
    );
    for (name, source, names) in [
        ("opaque", OPAQUE.to_owned(), vec!["baseCase"]),
        ("mixed", mixed, vec!["pick", "baseCase", "post"]),
    ] {
        let report = from_lean(&mut worker, &source, name);
        envelope(&report, &source, name, "retained");
        assert_eq!(report["class"], "opaque");
        assert_eq!(report["dependsOnRetainedSource"], true);
        assert!(report["lath"].is_null() && report["replay"].is_null());
        let original = &report["original"];
        assert_eq!(original["status"], "imported");
        assert_eq!(original["evidence"]["result"]["status"], "accepted");
        assert_eq!(original["environment"], report["environment"]);
        let declarations = rows(&original["declarations"]);
        assert_eq!(declarations.len(), names.len());
        for (row, expected) in declarations.iter().zip(names) {
            assert_eq!(row["name"], expected);
            assert_eq!(row["source"], excerpt(&source, &row["span"]));
        }
        let reason = rows(&report["diagnostics"]).last().unwrap();
        assert_eq!(reason["code"], "conversion.opaque");
        assert_eq!(
            excerpt(&source, &reason["span"]),
            "theorem baseCase : True := True.intro"
        );
        let mut archive: Value =
            serde_json::from_slice(&serde_json::to_vec(&report).unwrap()).unwrap();
        assert_eq!(recover(&archive).unwrap(), source);
        let corruptions = [
            ("source", json!("changed")),
            ("revision", json!("0".repeat(64))),
            ("version", json!(2)),
            ("source", Value::Null),
            ("identity", Value::Null),
            ("unit", json!("other")),
            ("environment", json!({"lean":"stale"})),
        ];
        for (field, bad) in corruptions {
            let saved = archive[field].take();
            archive[field] = bad;
            assert!(recover(&archive).is_err(), "{name} {field}");
            archive[field] = saved;
        }
        println!("T02 {name} retained");
    }
}

fn retained_heading(report: &Value, text: &str, stage: &str) {
    assert_eq!(report["class"], "opaque");
    assert_eq!(report["dependsOnRetainedSource"], true);
    assert_eq!(report["lath"], text);
    let check = &report[stage];
    assert_eq!(check["state"], "retained");
    assert_eq!(check["verified"], false);
    for key in ["baseline", "emission", "first", "second", "audit"] {
        assert!(
            check[key].is_null(),
            "Unexpected partial conversion at {key}"
        );
    }
    let reasons = rows(&check["diagnostics"]);
    assert_eq!(reasons.len(), 1);
    // The Lean input of the candidate test also has an unused premise.
    // Keep that warning before the single manuscript diagnostic.
    let original = rows(&report["original"]["diagnostics"]);
    let diagnostics = rows(&report["diagnostics"]);
    match stage {
        "original" => assert_eq!(diagnostics, reasons),
        "replay" => {
            assert_eq!(original.len(), 1);
            assert_eq!(original[0]["code"], "conversion.lean");
            assert_eq!(original[0]["severity"], "warning");
            assert_eq!(diagnostics.len(), 2);
            assert_eq!(&diagnostics[..1], original);
            assert_eq!(&diagnostics[1..], reasons);
        }
        _ => panic!("unknown title stage"),
    }
    let reason = &reasons[0];
    assert_eq!(reason["code"], "conversion.unrepresented");
    assert_eq!(reason["kind"], "paper");
    assert_eq!(reason["form"], "title");
    assert_eq!(reason["language"], "lath");
    assert_eq!(reason["revision"], digest(text.as_bytes()));
    assert_eq!(
        excerpt(text, &reason["span"]).trim_end(),
        "title \"Bounds\""
    );
}

#[test]
fn checked_counterexamples() {
    // Each replacement is a well-typed proof or definition in its own right.
    // It must fail comparison against the *original* for the selected change.
    let mut worker = worker();
    let valid = compare(&mut worker, PICK, "control", PICK_LATH);
    envelope(&valid, PICK, "control", "converted");
    println!("T02 unchanged converted");
    let candidate = format!("-- α\r\ntitle \"Bounds\"\r\n{PICK_LATH}");
    let retained = compare(&mut worker, PICK, "extra_title", &candidate);
    envelope(&retained, PICK, "extra_title", "retained");
    assert_eq!(retained["original"]["status"], "imported");
    retained_heading(&retained, &candidate, "replay");
    println!("T02 candidate_title retained");
    let alternative = PICK_LATH.replace("by h", "by k");
    let private = format!("private {PICK_LATH}");
    let trials = [
        ("premise", PICK, alternative.as_str()),
        ("visibility", PICK, private.as_str()),
        (
            "assumption",
            doc!("theorem claim (P Q : Prop) (h : P) (k : Q) : P := h"),
            "theorem claim\nlet P, Q : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby h\nend",
        ),
        (
            "definition",
            doc!("noncomputable def bump (n : ℕ) : ℕ := n + 1"),
            "define bump(n : ℕ) : ℕ = n + 2",
        ),
        (
            "cast",
            doc!("noncomputable def lift (n : ℕ) : ℝ := (↑(n + 1) : ℝ)"),
            "define lift(n : ℕ) : ℝ = (↑n : ℝ) + 1",
        ),
        (
            "order",
            doc!("noncomputable def firstVal : ℕ := 1\nnoncomputable def otherVal : ℕ := 2"),
            "define otherVal : ℕ = 2\ndefine firstVal : ℕ = 1",
        ),
        (
            "omission",
            doc!("noncomputable def firstVal : ℕ := 1\nnoncomputable def otherVal : ℕ := 2"),
            "define firstVal : ℕ = 1",
        ),
    ];
    for (id, source, replacement) in trials {
        let report = compare(&mut worker, source, id, replacement);
        envelope(&report, source, id, "mismatch");
        let original = &report["original"]["evidence"];
        let mut prior = 0;
        exchange(original, &mut prior);
        let alternate = replay(&report["replay"], &mut prior);
        assert_eq!(report["replay"]["revision"], digest(replacement.as_bytes()));
        let roots = rows(&original["result"]["declarations"]);
        let changed = rows(&alternate["declarations"]);
        match id {
            "premise" | "cast" | "definition" => {
                assert_eq!(core(&roots[0], "typeExpr"), core(&changed[0], "typeExpr"));
                assert_ne!(core(&roots[0], "bodyExpr"), core(&changed[0], "bodyExpr"));
            }
            "assumption" => assert_ne!(core(&roots[0], "typeExpr"), core(&changed[0], "typeExpr")),
            "visibility" => equivalent(&original["result"], alternate),
            "order" => assert_ne!(roots[0]["name"], changed[0]["name"]),
            "omission" => assert_eq!(roots.len(), changed.len() + 1),
            _ => unreachable!(),
        }
        let reason = rows(&report["diagnostics"]).last().unwrap();
        let (key, span) = match id {
            "visibility" => ("visibility", ""),
            "premise" | "definition" | "cast" => ("bodyExpr", "bodySpan"),
            "assumption" => ("typeExpr", "typeSpan"),
            "order" => ("name", "span"),
            "omission" => ("declarations", ""),
            _ => unreachable!(),
        };
        assert_eq!(
            reason["path"].as_str().unwrap().split('.').next(),
            Some(key),
            "{id}: {reason}"
        );
        if !span.is_empty() {
            assert_eq!(reason["code"], "correspondence.mismatch");
            assert_eq!(reason["span"], report["original"]["declarations"][0][span]);
        } else if id == "visibility" {
            assert_eq!(reason["code"], "correspondence.mismatch");
            assert_eq!(reason["expected"], "public");
            assert_eq!(reason["actual"], "private");
        } else {
            assert_eq!(reason["code"], "conversion.inventory");
        }
        assert!(!excerpt(source, &reason["span"]).is_empty());
        println!("T02 mismatch {id}");
    }
}

fn unsupported(worker: &mut Worker, id: &str, source: &str) {
    let error = inspect(source).expect_err(id);
    let report = from_lean(worker, source, id);
    envelope(&report, source, id, "unsupported");
    assert_eq!(report["class"], "unsupported");
    assert!(report["lath"].is_null() && report["replay"].is_null() && report["lowLevel"].is_null());
    let original = &report["original"];
    assert_eq!(original["submitted"], false);
    assert!(original["evidence"].is_null());
    assert_eq!(original["declarations"], json!([]));
    assert_eq!(original["diagnostics"], report["diagnostics"]);
    let diagnostic = &report["diagnostics"][0];
    assert_eq!(diagnostic["code"], "conversion.unsupported");
    assert_eq!(diagnostic["span"][0], error.offset);
    assert!(!diagnostic["message"].as_str().unwrap().is_empty());
    excerpt(source, &diagnostic["span"]);
}

fn marker(worker: &mut Worker) -> u64 {
    let report = import(worker, lean_inputs::CONTROL, "Marker");
    assert_eq!(report["status"], "imported");
    report["evidence"]["request"]["id"].as_u64().unwrap()
}

#[test]
fn preflight_and_failures() {
    let mut worker = worker();
    let before = marker(&mut worker);
    for (id, source) in lean_inputs::unsupported() {
        unsupported(&mut worker, id, &source);
        println!("T02 unsupported {id}");
    }
    // The legacy importer must not silently drop a malformed suffix.
    for (id, source) in [
        ("done", format!("{DIRECT}  done\n")),
        ("sorry", DIRECT.replace("lt_of_le_of_lt p q", "sorry")),
        (
            "axiom",
            format!("{}axiom fake : False", lean_inputs::STRICT),
        ),
        ("def", format!("{}def f := 0", lean_inputs::STRICT)),
        (
            "block",
            format!("{}/- unsupported block -/", lean_inputs::STRICT),
        ),
        ("trailing", format!("{}  done", lean_inputs::STRICT)),
    ] {
        unsupported(&mut worker, id, &source);
        println!("T02 legacy_lean {id}");
    }
    let missing = from_lean(&mut worker, PICK, "");
    envelope(&missing, PICK, "", "unsupported");
    assert_eq!(missing["original"]["submitted"], false);
    assert_eq!(marker(&mut worker), before + 1);
    println!("T02 zero_unsupported_requests");

    let wrong = "import Mathlib.Data.Real.Basic\r\n-- π\r\ntheorem t01Session (x : ℕ) : x < x := by rfl\r\n";
    for (id, source, status) in [
        ("bad_proof", wrong, "rejected"),
        (
            "unexpected_auxiliary",
            doc!("def t01Double (n : ℕ) : ℕ := n + n"),
            "audit_failed",
        ),
    ] {
        let report = from_lean(&mut worker, source, id);
        envelope(&report, source, id, "rejected");
        assert_eq!(report["original"]["evidence"]["result"]["status"], status);
        assert_eq!(report["original"]["declarations"], inspect(source).unwrap());
        assert!(report["replay"].is_null());
        if id == "bad_proof" {
            assert_eq!(
                excerpt(source, &report["original"]["diagnostics"][0]["span"]),
                "rfl"
            );
        }
        println!("T02 rejected {id}");
    }
    assert_eq!(marker(&mut worker), before + 4);
    worker.close();
    let failed = from_lean(&mut worker, PICK, "closed");
    envelope(&failed, PICK, "closed", "unavailable");
    assert!(failed["original"]["evidence"].is_null() && failed["replay"].is_null());
    assert_eq!(failed["original"]["diagnostics"][0]["code"], "closed");
    println!("T02 closed unavailable");
}

fn check_reverse(report: &Value, source: &str, id: &str, names: &[&str], status: &str) {
    envelope(report, source, id, status);
    let original = &report["original"];
    assert_eq!(original["revision"], report["revision"]);
    assert_eq!(report["lean"], original["emission"]["code"]);
    assert_eq!(original["emission"]["names"], json!(names));
    let mut previous = 0;
    let root = replay(original, &mut previous);
    let imported = &report["import"];
    assert_eq!(imported["source"], report["lean"]);
    assert_eq!(imported["environment"], report["environment"]);
    if status == "converted" {
        assert_eq!(imported["status"], "imported");
        exchange(&imported["evidence"], &mut previous);
        let typed = &imported["evidence"]["result"];
        equivalent(root, typed);
        linked(report, typed, &mut previous, names);
    } else {
        assert_eq!(report["class"], "opaque");
        assert_eq!(report["dependsOnRetainedSource"], true);
        assert_eq!(imported["status"], "unsupported");
        assert_eq!(imported["submitted"], false);
        let issue = rows(&report["diagnostics"]).last().unwrap();
        assert_eq!(issue["code"], "conversion.import");
        assert_eq!(issue["generated"], imported["diagnostics"][0]["span"]);
        assert_eq!(issue["cause"], imported["diagnostics"]);
        let origin = rows(&original["emission"]["origins"])
            .iter()
            .find(|o| o["id"] == issue["origin"])
            .unwrap();
        assert_eq!(issue["span"], origin["source"]);
        assert!(!excerpt(source, &issue["span"]).is_empty());
        assert!(report["replay"].is_null());
    }
    println!("T02 lath {id} {status}");
}

#[test]
fn explicit_manuscripts() {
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
        let report = from_lath(&mut worker, source, id);
        check_reverse(&report, source, id, &[name], "converted");
    }
    // The generated program and its import can agree while losing visibility.
    let source = "private define zeroNat : ℕ = 0";
    let private = from_lath(&mut worker, source, "private");
    envelope(&private, source, "private", "retained");
    assert_eq!(private["original"]["verified"], true);
    assert_eq!(private["import"]["status"], "imported");
    assert_eq!(private["class"], "opaque");
    assert_eq!(private["dependsOnRetainedSource"], true);
    assert_eq!(private["diagnostics"][0]["code"], "conversion.visibility");
    assert!(private["replay"].is_null());
    println!("T02 private retained");
    let source = "title \"Bounds\"\ndefine zeroNat : ℕ = 0";
    let retained = from_lath(&mut worker, source, "title");
    envelope(&retained, source, "title", "retained");
    retained_heading(&retained, source, "original");
    assert!(
        retained["lean"].is_null() && retained["import"].is_null() && retained["replay"].is_null()
    );
    println!("T02 title retained");
    for case in explicit_inputs::cases() {
        let report = from_lath(&mut worker, &case.source, case.id);
        check_reverse(&report, &case.source, case.id, case.names, "retained");
    }
    for (id, source, reason) in explicit_inputs::controls() {
        let state = match reason {
            "proof.hole" | "proof.incomplete_dependency" => "incomplete",
            _ => "rejected",
        };
        let report = from_lath(&mut worker, &source, id);
        envelope(&report, &source, id, state);
        let original = &report["original"];
        assert_eq!(original["verified"], false);
        assert_eq!(original["state"], state);
        assert!(
            rows(&original["diagnostics"])
                .iter()
                .any(|d| d["code"] == reason),
            "{id}: {}",
            original["diagnostics"]
        );
        assert!(report["replay"].is_null());
        println!("T02 lath {id} {state}");
    }
}

#[test]
fn legacy_lath_boundaries() {
    let mut worker = worker();
    let before = marker(&mut worker);
    let reject = |worker: &mut Worker, source: &str, id: &str| {
        let report = from_lath(worker, source, id);
        envelope(&report, source, id, "rejected");
        assert!(report["replay"].is_null());
        println!("T02 legacy_lath {id}");
    };
    let strict = include_str!("../../../examples/strict_bound.lath");
    for (id, source) in [
        ("larger", include_str!("../../../examples/larger.lath")),
        (
            "split_bound",
            include_str!("../../../examples/split_bound.lath"),
        ),
        (
            "step_bound",
            include_str!("../../../examples/step_bound.lath"),
        ),
        ("strict_bound", strict),
        (
            "successor",
            include_str!("../../../examples/successor.lath"),
        ),
    ] {
        let start = source.find("theorem ").unwrap();
        let lines: Vec<_> = source[start..].lines().collect();
        for n in 0..lines.len() {
            reject(&mut worker, &lines[..n].join("\n"), &format!("{id}.{n}"));
        }
    }
    reject(
        &mut worker,
        &strict.replace("a ≤ b  by", "≤ b  by"),
        "omission",
    );
    reject(
        &mut worker,
        strict.split_once("by hab").unwrap().0,
        "partial",
    );
    for sep in ['\r', '\u{85}', '\u{2028}', '\u{2029}'] {
        reject(
            &mut worker,
            &format!("{} -- comment{sep}theorem unfinished", strict.trim_end()),
            &format!("break.{}", sep as u32),
        );
    }
    assert_eq!(marker(&mut worker), before + 1);
}

#[test]
fn public_mathlib_calibration() {
    // Never send a Mathlib file to Lean. Only run the inert scanner over a
    // pinned declaration range under the one permissible import. A future
    // admission here requires a separate review of the full module context.
    let samples = [
        (
            "Logic/Basic",
            "47ef53e1724eb126d4ef38cdf14481087c52957efcc7cdd65bcc9eec75bfc918",
            [("Function.mt", 125, 125), ("congr_arg_heq", 50, 52)],
        ),
        (
            "Data/Set/Basic",
            "7ea2508e8de505d4afe889045ada2d1c4e3ac89558761a8a199d1d7dc00c1fa3",
            [
                ("Set.mem_of_mem_of_subset", 192, 193),
                ("SetCoe.forall", 148, 149),
            ],
        ),
        (
            "Data/Nat/Prime/Basic",
            "2e5f3c16a6e74b44fce13e1d73ef2d3a4c838548fdee3289cccb70d6e48bdf4a",
            [
                ("Nat.exists_dvd_of_not_prime2", 68, 71),
                ("Nat.Prime.eq_two_or_odd", 41, 43),
            ],
        ),
        (
            "Algebra/Group/Basic",
            "ac1ba27b5b42b73553d6d234754032aa2b17bf3ee74018b25d2e746a79965616",
            [("mul_left_comm", 114, 115), ("inv_unique", 202, 203)],
        ),
        (
            "Analysis/SpecialFunctions/Exp",
            "673508b7ab14e4a695dd5a288b07bee10458933518b6e4fc51986f63c20fdfcf",
            [
                ("Real.continuous_exp", 157, 158),
                ("Real.tendsto_exp_atTop", 213, 217),
            ],
        ),
    ];
    for (module, hash, decls) in samples {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../.lake/packages/mathlib/Mathlib")
            .join(format!("{module}.lean"));
        let body = std::fs::read_to_string(path).unwrap();
        assert_eq!(digest(body.as_bytes()), hash);
        for (name, first, last) in decls {
            let excerpt: String = body
                .split_inclusive('\n')
                .skip(first - 1)
                .take(last - first + 1)
                .collect();
            assert!(excerpt.contains(name.rsplit('.').next().unwrap()));
            let prefix = "import Mathlib.Data.Real.Basic\n\n";
            let source = format!("{prefix}{excerpt}");
            let failure = inspect(&source).expect_err(name);
            let offset = failure.offset.checked_sub(prefix.len()).unwrap();
            assert!(offset < excerpt.len() && excerpt.is_char_boundary(offset));
            println!("T02 sample {name} unsupported {offset} {}", failure.message);
        }
    }
}
