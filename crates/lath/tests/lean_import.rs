//! T01 public controls. A source can reach the pinned worker only after the
//! entire document passes the import grammar. Never forward a raw test frame.
#![cfg(all(feature = "qualification", target_os = "linux"))]

use lath_preview::{
    lean_import::{import, inspect},
    worker::Worker,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::time::Duration;

macro_rules! doc {
    ($body:literal) => {
        concat!("import Mathlib.Data.Real.Basic\n\n", $body, "\n")
    };
}

const LARGER: &str = include_str!("../../../examples/larger.lean");
const SPLIT: &str = include_str!("../../../examples/split_bound.lean");
const STEP: &str = include_str!("../../../examples/step_bound.lean");
const STRICT: &str = include_str!("../../../examples/strict_bound.lean");
const SUCCESSOR: &str = include_str!("../../../examples/successor.lean");
const WRAPPED:&str = "import Mathlib.Data.Real.Basic\r\n\r\n-- π and #eval are inert here\r\nlemma t01Wrapped (n : ℕ)\r\n  (h : n ≤ 1) : n ≤ 1 := by exact h -- trailing comment\r\n";
const CONTROL: &str = doc!("theorem t01Session (x : ℕ) : x = x := rfl");

// Handwritten inventory, in source order. Each entry records Lean source
// form, declaration name, proof layout and an expected constant in its body.
type Entry = (&'static str, &'static str, &'static str, &'static str);
type Case = (&'static str, &'static str, &'static [Entry]);
const VALID: &[Case] = &[
    (
        "larger",
        LARGER,
        &[(
            "theorem",
            "larger",
            "intro refine calc link",
            "Exists.intro",
        )],
    ),
    (
        "split",
        SPLIT,
        &[(
            "theorem",
            "split_bound",
            "rcases case calc link link case calc link link",
            "lt_or_eq_of_le",
        )],
    ),
    (
        "step",
        STEP,
        &[(
            "theorem",
            "step_bound",
            "intro induction case calc link case calc link",
            "Nat.succ_le_succ",
        )],
    ),
    (
        "strict",
        STRICT,
        &[("theorem", "strict_bound", "calc link link", "Trans.trans")],
    ),
    (
        "successor",
        SUCCESSOR,
        &[
            ("def", "bump", "definition", "HAdd.hAdd"),
            ("theorem", "bump_larger", "calc link link", "bump"),
        ],
    ),
    (
        "direct",
        doc!("lemma t01Direct (a b c : ℝ) (h : a ≤ b) (k : b < c) : a < c := lt_of_le_of_lt h k"),
        &[("lemma", "t01Direct", "direct", "lt_of_le_of_lt")],
    ),
    (
        "refl",
        CONTROL,
        &[("theorem", "t01Session", "direct", "rfl")],
    ),
    (
        "quoted",
        doc!("theorem «t01Quoted» («x» : ℝ) : «x» = «x» := by rfl"),
        &[("theorem", "t01Quoted", "rfl", "Eq.refl")],
    ),
    (
        "indented",
        doc!("lemma t01Indented (n : ℕ) : n = n := by\n  rfl"),
        &[("lemma", "t01Indented", "rfl", "Eq.refl")],
    ),
    (
        "wrapped",
        WRAPPED,
        &[("lemma", "t01Wrapped", "exact", "LE.le")],
    ),
    (
        "intro",
        doc!("theorem t01Intro : ∀ x : ℕ, x = x := by\n  intro x\n  exact rfl"),
        &[("theorem", "t01Intro", "intro exact", "rfl")],
    ),
    (
        "predicate",
        doc!("def t01Same (n : ℕ) : Prop := n = n"),
        &[("def", "t01Same", "definition", "Eq")],
    ),
    (
        "cast",
        doc!("noncomputable def t01Lift (n : ℕ) : ℝ := (↑n : ℝ)"),
        &[("def", "t01Lift", "definition", "Nat.cast")],
    ),
    (
        "comprehension",
        doc!("noncomputable def t01Points : Set ℝ := {x | x < 1}"),
        &[("def", "t01Points", "definition", "setOf")],
    ),
    (
        "intersection",
        doc!("theorem t01Member (A B : Set ℕ) (x : ℕ) (h : x ∈ A ∩ B) : x ∈ A := And.left h"),
        &[("theorem", "t01Member", "direct", "And.left")],
    ),
    (
        "conjunction",
        doc!("theorem t01Pair (A B : Prop) (ha : A) (hb : B) : A ∧ B := And.intro ha hb"),
        &[("theorem", "t01Pair", "direct", "And.intro")],
    ),
    (
        "tuple",
        doc!("theorem t01Tuple (P Q : Prop) (h : P) (k : Q) : P ∧ Q := ⟨h, k⟩"),
        &[("theorem","t01Tuple","direct","And.intro")],
    ),
    (
        "nested_application",
        doc!("theorem t01Symmetry (a b : ℕ) (h : a = b) : a = b := Eq.symm (Eq.symm h)"),
        &[("theorem","t01Symmetry","direct","Eq.symm")],
    ),
    (
        "calculation_terms",
        doc!("theorem t01Calc (n : ℕ) : n = n := by\n  calc\n    n = n := by exact rfl\n    _ = n := by rfl"),
        &[("theorem","t01Calc","calc link link","Trans.trans")],
    ),
    (
        "function",
        doc!("theorem t01Function (f : ℕ → ℝ) (x : ℕ) : f x = f x := by exact rfl"),
        &[("theorem", "t01Function", "exact", "rfl")],
    ),
];

fn unsupported() -> Vec<(&'static str, String)> {
    let mut cases: Vec<_> = [
        ("empty", ""),
        (
            "reserved_local",
            doc!("theorem local (n : ℕ) : n = n := rfl"),
        ),
        ("reserved_class", doc!("def class (n : ℕ) : Prop := n = n")),
        (
            "reserved_infix",
            doc!("lemma t (infix : ℕ) : infix = infix := rfl"),
        ),
        (
            "forward_ref",
            doc!("theorem t (n : ℕ) : n = n := later n\ntheorem later (n : ℕ) : n = n := rfl"),
        ),
        ("shadow", doc!("def t (n : ℕ) (n : ℕ) : Prop := n = n")),
        (
            "bad_tuple",
            doc!("theorem t (P : Prop) (h : P) : P ∧ P := ⟨h, sorry⟩"),
        ),
        (
            "bad_cast",
            doc!("noncomputable def t (n : ℕ) : ℝ := (↑n : ℕ)"),
        ),
        (
            "bad_set",
            doc!("noncomputable def t : Set ℕ := {x | y = 1}"),
        ),
        (
            "bad_function",
            doc!("theorem t (f : ℕ → ℝ) (x : ℕ) : f x = g x := by exact rfl"),
        ),
        (
            "bad_power",
            doc!("noncomputable def t (x : ℝ) : ℝ := x ^ 3"),
        ),
        (
            "bad_reflexivity",
            doc!("theorem t (n : ℕ) : n = n := by rfl sorry"),
        ),
        (
            "late_directive",
            doc!("lemma t (n : ℕ) : n = n := rfl\nnoncomputable def t2 : ℕ := 0\nrun_cmd pure ()"),
        ),
        ("no_import", "theorem t : (0 : ℕ) = 0 := rfl"),
        (
            "wrong_import",
            "import Mathlib\n\ntheorem t : (0 : ℕ) = 0 := rfl",
        ),
        (
            "extra_import",
            doc!("import Lean\ntheorem t : (0 : ℕ) = 0 := rfl"),
        ),
        (
            "suffix_import",
            "import Mathlib.Data.Real.Basic.Extra\n\ntheorem t : (0 : ℕ) = 0 := rfl",
        ),
        ("no_declaration", "import Mathlib.Data.Real.Basic\n"),
        ("axiom", doc!("axiom bad : False")),
        ("opaque", doc!("opaque bad : ℕ := 0")),
        ("unsafe", doc!("unsafe def bad : ℕ := 0")),
        ("instance", doc!("instance bad : Inhabited ℕ := ⟨0⟩")),
        ("modifier", doc!("@[simp] theorem t (n : ℕ) : n = n := rfl")),
        (
            "namespace",
            doc!("namespace X\ntheorem t (n : ℕ) : n = n := rfl\nend X"),
        ),
        (
            "options",
            doc!("set_option autoImplicit true\ntheorem t : x = x := rfl"),
        ),
        ("initializer", doc!("initialize sample : Nat ← pure 0")),
        ("macro", doc!("macro \"sample\" : term => `(0)")),
        ("directive", doc!("#eval 2 + 2")),
        (
            "after_valid",
            doc!("theorem ok (n : ℕ) : n = n := rfl\n#check Nat"),
        ),
        (
            "duplicate",
            doc!("theorem t (n : ℕ) : n = n := rfl\nlemma t (n : ℕ) : n = n := rfl"),
        ),
        (
            "after_comment",
            doc!("theorem ok (n : ℕ) : n = n := rfl -- π\n  #eval 1"),
        ),
        (
            "block_comment",
            doc!("/- comment -/ theorem t (n : ℕ) : n = n := rfl"),
        ),
        (
            "smuggled",
            doc!("theorem t (n : ℕ) : n = n := rfl; #eval 1"),
        ),
        ("admission", doc!("theorem t (n : ℕ) : n = n := by sorry")),
        ("alias", doc!("lemma t (n : ℕ) : n = n := by admit")),
        (
            "admission_term",
            doc!("lemma t (n : ℕ) : n = n := sorryAx _ true"),
        ),
        (
            "quoted_head",
            doc!("lemma t (n : ℕ) : n = n := «sorryAx» _ true"),
        ),
        (
            "nested",
            doc!("theorem t (n : ℕ) : n = n := by exact Eq.symm (by sorry)"),
        ),
        (
            "native",
            doc!("theorem t : (1 : ℕ) = 1 := by native_decide"),
        ),
        (
            "tactic",
            doc!("theorem t (n : ℕ) : n = n := by run_tac pure ()"),
        ),
        (
            "embedded",
            doc!("theorem t (n : ℕ) : n = n := by exact run_elab pure ()"),
        ),
        (
            "tactic_term",
            doc!("noncomputable def t (n : ℕ) : ℕ := by exact n"),
        ),
        ("def_type", doc!("def t : IO Unit := pure ()")),
        ("def_body", doc!("def t (n : ℕ) : Prop := sorry")),
        (
            "quoted_injection",
            doc!("theorem «x\n#eval 0» (n : ℕ) : n = n := rfl"),
        ),
        ("literal", doc!("def t : ℕ := 0\0#eval 0")),
        ("unfinished", doc!("theorem t (n : ℕ) : n = n := by")),
        (
            "refl_tail",
            doc!("theorem t (n : ℕ) : n = n := by rfl\n  done"),
        ),
        (
            "refl_trailing",
            doc!("lemma t (n : ℕ) : n = n := by\n  rfl\n  done"),
        ),
        ("no_reason", doc!("theorem t (n : ℕ) : n = n := by exact")),
        (
            "broken_header",
            doc!("lemma t (n : ℕ)\n  (h : n = n : n = n := h"),
        ),
        (
            "placeholder",
            doc!("theorem t (n : ℕ) : n = n := by exact ?_"),
        ),
        (
            "hidden_direct",
            doc!("theorem t (n : ℕ) : n = n := Lean.ofReduceBool rfl"),
        ),
    ]
    .into_iter()
    .map(|(id, source)| (id, source.to_owned()))
    .collect();
    for (id, source, from, to) in [
        ("no_intro_name", LARGER, "intro x", "intro"),
        ("witness_admission", LARGER, "?_", "sorry"),
        ("branch_tactic", SPLIT, "rcases", "cases"),
        ("branch_extra", SPLIT, "hlt | heq", "hlt | heq | hidden"),
        (
            "induction_rule",
            STEP,
            "induction n with",
            "induction n using Nat.rec with",
        ),
        (
            "case_tactic",
            STEP,
            "| zero =>",
            "| zero => run_tac pure ()",
        ),
        (
            "calc_tactic",
            STRICT,
            "_ < c := hbc",
            "_ < c := by assumption",
        ),
        ("empty_link", STRICT, "_ < c := hbc", "_ < c :="),
        ("def_command", SUCCESSOR, "x + 1", "run_elab pure ()"),
    ] {
        assert!(source.contains(from));
        cases.push((id, source.replacen(from, to, 1)));
    }
    cases.push((
        "long_name",
        format!(
            "import Mathlib.Data.Real.Basic\nlemma {} (n : ℕ) : n = n := rfl",
            "x".repeat(129)
        ),
    ));
    cases.push((
        "long_number",
        format!(
            "import Mathlib.Data.Real.Basic\nnoncomputable def t : ℕ := {}",
            "1".repeat(257)
        ),
    ));
    cases.push((
        "deep_term",
        format!(
            "import Mathlib.Data.Real.Basic\nnoncomputable def t : ℕ := {}0{}",
            "(".repeat(50),
            ")".repeat(50)
        ),
    ));
    cases.push((
        "oversize",
        format!("-- {}\n{CONTROL}", "x".repeat(1_048_576)),
    ));
    cases
}

fn span(item: &Value, key: &str) -> [usize; 2] {
    serde_json::from_value(item[key].clone()).unwrap()
}

fn excerpt<'a>(source: &'a str, item: &Value, key: &str) -> &'a str {
    let [start, end] = span(item, key);
    assert!(start < end, "empty {key}");
    &source[start..end]
}

fn rows(value: &Value) -> &[Value] {
    value.as_array().unwrap()
}

fn locations(source: &str, entries: &[Entry], parsed: &Value) {
    let mut previous = 0;
    assert_eq!(rows(parsed).len(), entries.len());
    for (item, &(kind, name, layout, _)) in rows(parsed).iter().zip(entries) {
        assert_eq!(item["kind"], kind);
        assert_eq!(item["name"], name);
        let [start, end] = span(item, "span");
        assert!(previous <= start);
        previous = end;
        assert_eq!(item["source"], excerpt(source, item, "span"));
        let [a, b] = span(item, "typeSpan");
        let [c, d] = span(item, "bodySpan");
        assert!(start < a && a < b && b < c && c < d && d == end);
        assert_eq!(source[b..c].trim(), ":=");
        assert_eq!(item["body"], excerpt(source, item, "bodySpan"));
        let provenance = rows(&item["provenance"]);
        let kinds: Vec<_> = provenance
            .iter()
            .map(|p| p["kind"].as_str().unwrap())
            .collect();
        assert_eq!(kinds.join(" "), layout, "{name}");
        let mut cursor = c;
        for step in provenance {
            let [from, to] = span(step, "span");
            assert!(cursor <= from && from < to && to <= d, "{name}: {step}");
            assert_eq!(step["source"], &source[from..to]);
            cursor = to;
        }
        assert_eq!(cursor, d);
        if kind == "def" {
            assert_eq!(provenance[0]["span"], item["bodySpan"]);
        }
    }
}

mod boundaries {
    use super::*;
    #[test]
    fn reject_before_elaboration() {
        for (id, source) in unsupported() {
            let error = inspect(&source).expect_err(id);
            assert!(source.is_char_boundary(error.offset), "{id}: {error:?}");
            println!("T01 unsupported {id}");
        }
    }

    #[test]
    fn point_to_the_offending_input() {
        for (source, token) in [
            (doc!("theorem t (x : ℝ) : x = x := by sorry"), "sorry"),
            (doc!("-- byte π\n#eval 0"), "#"),
            (
                doc!("theorem t (x : ℕ) : x = x := rfl\naxiom x : False"),
                "axiom",
            ),
        ] {
            let error = inspect(source).unwrap_err();
            assert_eq!(error.offset, source.find(token).unwrap(), "{error:?}");
        }
    }
}

mod locations {
    use super::*;

    #[test]
    fn declaration_and_proof_inventory() {
        for &(id, source, entries) in VALID {
            let parsed = inspect(source).unwrap_or_else(|e| panic!("{id}: {e:?}"));
            locations(source, entries, &parsed);
            println!("T01 inspected {id}");
        }
    }

    #[test]
    fn original_bytes_and_ranges() {
        let parsed = inspect(WRAPPED).unwrap();
        let lemma = &parsed[0];
        assert_eq!(
            lemma["source"],
            "lemma t01Wrapped (n : ℕ)\r\n  (h : n ≤ 1) : n ≤ 1 := by exact h"
        );
        assert_eq!(excerpt(WRAPPED, lemma, "typeSpan"), "n ≤ 1");
        assert_eq!(excerpt(WRAPPED, lemma, "bodySpan"), "by exact h");
        assert_eq!(lemma["provenance"][0]["source"], "exact h");
        let first = &inspect(SUCCESSOR).unwrap()[0];
        assert_eq!(
            first["source"],
            "noncomputable def bump (x : ℝ) : ℝ := x + 1"
        );
        assert_eq!(first["body"], "x + 1");
        let calc = &inspect(STRICT).unwrap()[0];
        assert_eq!(calc["provenance"][1]["source"], "a ≤ b := hab");
        assert_eq!(calc["provenance"][2]["source"], "_ < c := hbc");
    }
}

fn digest(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for b in Sha256::digest(bytes) {
        write!(&mut hex, "{b:02x}").unwrap();
    }
    hex
}

fn envelope(report: &Value, source: &str, unit: &str, status: &str) {
    assert_eq!(report["version"], 1);
    assert_eq!(report["verified"], false);
    assert_eq!(report["source"], source);
    assert_eq!(report["revision"], digest(source.as_bytes()));
    assert_eq!(report["unit"], unit);
    assert_eq!(
        report["status"], status,
        "{}: {}",
        unit, report["diagnostics"]
    );
    let env = &report["environment"];
    let manifest = include_bytes!("../../../lake-manifest.json");
    let packages: Value = serde_json::from_slice(manifest).unwrap();
    let mathlib = rows(&packages["packages"])
        .iter()
        .find(|p| p["name"] == "mathlib")
        .unwrap();
    assert_eq!(env["protocol"], 2);
    assert_eq!(env["lean"], include_str!("../../../lean-toolchain").trim());
    assert_eq!(env["mathlib"], mathlib["rev"]);
    assert_eq!(env["manifest"], digest(manifest));
    assert_eq!(
        env["adapter"],
        digest(include_bytes!("../../../backends/lean/Main.lean"))
    );
    assert_eq!(
        env["search"],
        digest(include_bytes!("../../../backends/lean/Search.lean"))
    );
}

fn mapped_tokens(source: &str, report: &Value) {
    let generated = report["evidence"]["request"]["params"]["code"]
        .as_str()
        .unwrap();
    assert!(!generated.contains("#eval"));
    let mut masked = source.as_bytes().to_vec();
    let mut offset = 0;
    for line in source.split_inclusive('\n') {
        let visible = line.trim_end_matches(['\r', '\n']);
        if let Some(start) = visible.find("--") {
            masked[offset + start..offset + visible.len()].fill(b' ');
        }
        offset += line.len();
    }
    assert_eq!(generated.as_bytes(), masked);
    let mut i = 0;
    let mut j = 0;
    for pair in rows(&report["mapping"]) {
        let [[a, b], [c, d]]: [[usize; 2]; 2] = serde_json::from_value(pair.clone()).unwrap();
        assert!(i <= a && a < b && j <= c && c < d);
        for line in source[i..a].lines() {
            assert!(
                line.trim().is_empty() || line.trim_start().starts_with("--"),
                "lost input: {line}"
            );
        }
        assert!(generated[j..c].trim().is_empty());
        let original = &source[a..b];
        let sent = &generated[c..d];
        assert_eq!([a, b], [c, d]);
        assert_eq!(original, sent);
        i = b;
        j = d;
    }
    assert!(source[i..]
        .lines()
        .all(|l| l.trim().is_empty() || l.trim_start().starts_with("--")));
    assert!(generated[j..].trim().is_empty());
}

fn core_checked(core: &Value) {
    assert!(!core["type"].as_str().unwrap().is_empty());
    assert_eq!(core["imports"], json!(["Mathlib.Data.Real.Basic"]));
    assert!(core["levelParams"].is_array());
    assert!(rows(&core["axioms"]).iter().all(|a| matches!(
        a.as_str(),
        Some("propext" | "Classical.choice" | "Quot.sound")
    )));
    let mut constants = BTreeSet::new();
    for side in ["typeExpr", "bodyExpr"] {
        let graph = &core[side];
        let nodes = rows(&graph["nodes"]);
        assert!(!nodes.is_empty());
        assert_eq!(graph["root"], nodes.len() - 1);
        assert!(core["instances"][side].is_array());
        for node in nodes {
            if node["kind"] == "const" {
                assert!(node["levels"].is_array());
                constants.insert(node["name"].as_str().unwrap());
            }
        }
    }
    assert!(!constants.contains("sorryAx"));
    assert_eq!(core["dependencies"], json!(constants));
}

fn checked(worker: &mut Worker, unit: &str, source: &str, entries: &[Entry]) -> Value {
    let report = import(worker, source, unit);
    envelope(&report, source, unit, "imported");
    assert_eq!(report["submitted"], true);
    assert_eq!(report["declarations"], inspect(source).unwrap());
    locations(source, entries, &report["declarations"]);
    let request = &report["evidence"]["request"];
    let result = &report["evidence"]["result"];
    assert_eq!(request["method"], "verify");
    assert_eq!(request["version"], 2);
    let names: Vec<_> = entries.iter().map(|entry| entry.1).collect();
    assert_eq!(request["params"]["names"], json!(names));
    assert_eq!(request["params"]["closure"], 1);
    assert_eq!(result["status"], "accepted");
    let names: BTreeSet<_> = rows(&result["closure"])
        .iter()
        .map(|r| r["name"].as_str().unwrap())
        .collect();
    for root in rows(&result["declarations"])
        .iter()
        .chain(rows(&result["auxiliaryEvidence"]))
    {
        assert!(names.contains(root["name"].as_str().unwrap()));
        for axiom in rows(&root["axioms"]) {
            assert!(names.contains(axiom.as_str().unwrap()));
        }
    }
    assert_eq!(rows(&result["declarations"]).len(), entries.len());
    mapped_tokens(source, &report);
    for (row, &(kind, name, _, head)) in rows(&result["declarations"]).iter().zip(entries) {
        assert_eq!(row["name"], name);
        assert_eq!(row["kind"], if kind == "def" { "def" } else { "theorem" });
        core_checked(row);
        assert_eq!(result["axioms"][name], row["axioms"]);
        assert_eq!(result["unapproved"][name], json!([]));
        if !head.is_empty() {
            assert!(
                rows(&row["bodyExpr"]["nodes"])
                    .iter()
                    .any(|n| n["kind"] == "const" && n["name"] == head),
                "missing original proof or definition constant {head} in {name}"
            );
        }
        if name == "t01Lift" {
            assert!(!rows(&row["instances"]["bodyExpr"]).is_empty());
            assert!(rows(&row["dependencies"])
                .iter()
                .any(|d| d == "Real.instNatCast"));
        }
    }
    assert_eq!(
        rows(&result["auxiliaries"]).len(),
        rows(&result["auxiliaryEvidence"]).len()
    );
    for aux in rows(&result["auxiliaryEvidence"]) {
        assert!(names.contains(&aux["owner"].as_str().unwrap()));
        core_checked(aux);
    }
    report
}

fn sequence(report: &Value) -> u64 {
    report["evidence"]["request"]["id"].as_u64().unwrap()
}

mod live {
    use super::*;

    #[test]
    fn public_sources_and_original_premise() {
        let mut worker = Worker::start(Duration::from_secs(90)).unwrap();
        for &(id, source, entries) in VALID {
            checked(&mut worker, id, source, entries);
            println!("T01 imported {id}");
        }

        // Both choices prove the same statement. Distinguish the original
        // local premise by its actual de Bruijn index in the checked proof.
        let mut original = None;
        for (premise, index) in [("h", 1), ("k", 0)] {
            let source=format!("import Mathlib.Data.Real.Basic\n\ntheorem t01Pick (P : Prop) (h k : P) : P := {premise}\n");
            let report = checked(
                &mut worker,
                premise,
                &source,
                &[("theorem", "t01Pick", "direct", "")],
            );
            let core = &report["evidence"]["result"]["declarations"][0];
            if let Some(first) = original {
                assert_eq!(core["typeExpr"], first);
            }
            original = Some(core["typeExpr"].clone());
            let proof = &core["bodyExpr"];
            let nodes = rows(&proof["nodes"]);
            let mut term = &nodes[proof["root"].as_u64().unwrap() as usize];
            for name in ["P", "h", "k"] {
                assert_eq!(term["kind"], "lambda");
                assert_eq!(term["name"], name);
                term = &nodes[term["body"].as_u64().unwrap() as usize];
            }
            assert_eq!(term["kind"], "bvar");
            assert_eq!(term["index"], index);
            assert_eq!(
                report["declarations"][0]["provenance"][0]["source"],
                premise
            );
        }
        println!("T01 evidence premise_identity");
    }

    #[test]
    fn no_unsupported_request_and_fresh_command_states() {
        let mut worker = Worker::start(Duration::from_secs(90)).unwrap();
        let entry = [("theorem", "t01Session", "direct", "rfl")];
        let before = checked(&mut worker, "Before", CONTROL, &entry);
        for (id, source) in unsupported() {
            let error = inspect(&source).expect_err(id);
            let report = import(&mut worker, &source, id);
            envelope(&report, &source, id, "unsupported");
            assert_eq!(report["submitted"], false, "{id}");
            assert_eq!(report["evidence"], Value::Null);
            assert_eq!(report["declarations"], json!([]));
            assert_eq!(report["mapping"], json!([]));
            let d = &report["diagnostics"][0];
            assert_eq!(d["code"], "conversion.unsupported");
            let [a, b] = span(d, "span");
            assert_eq!(a, error.offset);
            assert!(a <= b && source.is_char_boundary(a) && source.is_char_boundary(b));
            assert!(!d["message"].as_str().unwrap().is_empty());
            println!("T01 inert {id}");
        }
        let missing = import(&mut worker, CONTROL, "");
        envelope(&missing, CONTROL, "", "unsupported");
        assert_eq!(missing["submitted"], false);

        // Each handshake or verify frame increments this worker's request ID.
        // Only the two fully supported sources can have reached the adapter.
        let after = checked(&mut worker, "After", CONTROL, &entry);
        assert_eq!(sequence(&after), sequence(&before) + 1);
        assert_eq!(
            before["evidence"]["result"]["declarations"],
            after["evidence"]["result"]["declarations"]
        );
        println!("T01 evidence zero_unsupported_requests");

        let wrong="import Mathlib.Data.Real.Basic\r\n-- π\r\ntheorem t01Session (x : ℕ) : x < x := by rfl\r\n";
        let failed = import(&mut worker, wrong, "FalseConclusion");
        envelope(&failed, wrong, "FalseConclusion", "rejected");
        assert_eq!(failed["submitted"], true);
        assert_eq!(failed["evidence"]["result"]["status"], "rejected");
        assert_eq!(failed["declarations"], inspect(wrong).unwrap());
        assert_eq!(failed["diagnostics"][0]["code"], "conversion.lean");
        assert_eq!(excerpt(wrong, &failed["diagnostics"][0], "span"), "rfl");
        println!("T01 evidence rejected_proof");

        let compiled = doc!("def t01Double (n : ℕ) : ℕ := n + n");
        let audit = import(&mut worker, compiled, "UnexpectedDeclarations");
        envelope(&audit, compiled, "UnexpectedDeclarations", "rejected");
        assert_eq!(audit["evidence"]["result"]["status"], "audit_failed");
        assert_eq!(audit["declarations"], inspect(compiled).unwrap());
        println!("T01 evidence extra_declarations");

        let fresh = checked(&mut worker, "Recovered", CONTROL, &entry);
        assert_eq!(sequence(&fresh), sequence(&after) + 3);
        worker.close();
        let unavailable = import(&mut worker, CONTROL, "Closed");
        envelope(&unavailable, CONTROL, "Closed", "unavailable");
        assert!(unavailable["evidence"].is_null());
        assert_eq!(unavailable["diagnostics"][0]["code"], "closed");
        assert_eq!(unavailable["declarations"], inspect(CONTROL).unwrap());
        println!("T01 evidence closed_session");
    }
}
