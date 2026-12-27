//! A project import has no authority in the standalone proof environment.

use lath_preview::{mir, parser};
use serde_json::json;

const EXAMPLE: &str = include_str!("../../../tests/formal/Alternatives.lath");

#[test]
fn unused_assumptions_and_local_definitions_preserve_arguments_and_scope() {
    let source = "module Examples.Introduction
import Mathlib.Data.Real.Basic
namespace Examples

theorem preserve
  assume _ : 0 < 1
  show ∀ x : ℕ, x = 0 → x = 0
proof
  take x
  assume equal
  let y = x
  by (equal : y = 0)
end
";
    let report = mir::library::compile(source).unwrap();
    assert_eq!(report["state"], "pending", "{report}");
    let code = report["emission"]["code"].as_str().unwrap();
    assert!(code.contains(" (_ : (0 < 1))"));
    assert!(code.contains("  intro «x» «equal»\n  let «y» := «x»\n"));
    let mut fragments = Vec::new();
    for row in report["emission"]["mapping"].as_array().unwrap() {
        let range = |key: &str| {
            row[key][0].as_u64().unwrap() as usize..row[key][1].as_u64().unwrap() as usize
        };
        let origin = source[range("span")].trim();
        if matches!(origin, "take x" | "assume equal") {
            fragments.push(&code[range("lean")]);
        }
    }
    assert_eq!(fragments, ["  intro «x»", " «equal»\n"]);
    reject(&source.replace("let y = x", "let y = y"), "scope.unknown");
    reject(&source.replace("let y = x", "let x = x"), "scope.duplicate");
    reject(
        &source.replace("equal : y", "equal : missing"),
        "scope.unknown",
    );
}

#[test]
fn library_proofs_require_their_own_environment() {
    for input in [EXAMPLE.to_owned(), EXAMPLE.replace('\n', "\r\n")] {
        let parsed = parser::parse(&input, "document").unwrap();
        assert!(parsed.complete && !parsed.verified);
        let result = mir::resolve(&input, "Examples.Alternatives").unwrap();
        assert_eq!(result["diagnostics"][0]["code"], "module.environment");
        assert!(result["mir"].is_null());
        assert_eq!(result["verified"], false);
        assert_eq!(result["complete"], false);
    }
}

#[test]
fn no_tactic_or_missing_branch_is_a_project_proof() {
    for replacement in [
        "by Lean exact h",
        "by sorry",
        "by ?",
        "by admit",
        "by h; skip",
    ] {
        let input = EXAMPLE.replace("by contradiction nonzero zero", replacement);
        assert!(!parser::parse(&input, "document").unwrap().complete);
    }
    let left = EXAMPLE.split("  case right").next().unwrap();
    let partial = format!("{left}end\n");
    assert!(!parser::parse(&partial, "document").unwrap().complete);
}

fn reject(source: &str, code: &str) {
    let report = mir::library::compile(source).unwrap();
    assert_eq!(report["verified"], false);
    assert_eq!(report["state"], "rejected");
    assert!(report["emission"].is_null());
    assert_eq!(report["diagnostics"][0]["code"], code, "{source}");
}

#[test]
fn witness_and_branches_have_disjoint_scope() {
    for (before, after, diagnostic) in [
        ("nonpositive positive", "nonpositive zero", "scope.unknown"),
        ("from proposed", "from n", "scope.unknown"),
        ("from proposed", "from impossible", "scope.unknown"),
        (
            "nonzero, nonpositive",
            "nonzero, nonzero",
            "scope.duplicate",
        ),
        ("case left zero", "case left nonpositive", "scope.duplicate"),
        (
            "Nat.eq_zero_or_pos",
            "Examples.impossible",
            "module.reference",
        ),
        ("Nat.eq_zero_or_pos", "sorryAx", "module.reference"),
        (
            "Nat.eq_zero_or_pos",
            "\"Nat.x) run_cmd\"",
            "module.reference",
        ),
        (
            "Nat.eq_zero_or_pos",
            "\"Nat.x»\n#eval 1\"",
            "syntax.invalid",
        ),
        (
            "Mathlib.Data.Real.Basic",
            "Examples.Alternatives",
            "module.import",
        ),
    ] {
        reject(&EXAMPLE.replace(before, after), diagnostic);
    }
    reject("theorem x\nshow P\nproof\nby x\nend", "module.required");
}

#[test]
fn steps_are_mapped_to_the_immutable_source() {
    let report = mir::library::compile(EXAMPLE).unwrap();
    assert_eq!(report["verified"], false);
    assert_eq!(report["state"], "pending");
    assert_eq!(report["mir"]["extensions"], json!({"libraryProofs":1}));
    let out = &report["emission"];
    assert_eq!(out["imports"], json!(["Mathlib.Data.Real.Basic"]));
    assert_eq!(out["names"], json!(["Examples.impossible"]));
    let code = out["code"].as_str().unwrap();
    assert!(code.contains("obtain ⟨«n», «nonzero», «nonpositive»⟩ := «proposed»"));
    assert!(code.contains("_root_.«Nat».«eq_zero_or_pos» «n»"));
    let mut last = 0;
    for row in out["mapping"].as_array().unwrap() {
        let bounds = |key: &str| {
            row[key][0].as_u64().unwrap() as usize..row[key][1].as_u64().unwrap() as usize
        };
        let range = bounds("lean");
        assert_eq!(last, range.start);
        last = range.end;
        let input = &EXAMPLE[bounds("span")];
        if code[range].contains("«nonpositive» «positive»") {
            assert_eq!(input.trim(), "by contradiction nonpositive positive");
        }
        assert!(report["mir"]["syntax"]
            .as_array()
            .unwrap()
            .iter()
            .any(|n| n["id"] == row["origin"] && n["span"] == row["span"]));
    }
    assert_eq!(last, code.len());
    // The kernel still has to reject well-scoped, ill-typed applications.
    let bad = mir::library::compile(&EXAMPLE.replace("nonpositive positive", "nonzero positive"))
        .unwrap();
    assert_eq!(bad["state"], "pending");
    assert_eq!(bad["verified"], false);
    assert_ne!(bad["mir"]["revision"], report["mir"]["revision"]);
}

#[test]
fn library_names_are_identifiers_and_theorems_are_ordered() {
    let source="module A\nimport Library\nnamespace A\nuse \"Lib.ℓ2_theorem\" as fact\nuse Lib.P as P\ntheorem first\nshow P\nproof\nby fact\nend\nlemma second\nshow P ∧ P\nproof\nfirst part\nby first\nsecond part\nby first\nend\n";
    let report = mir::library::compile(source).unwrap();
    assert_eq!(report["emission"]["names"], json!(["A.first", "A.second"]));
    let code = report["emission"]["code"].as_str().unwrap();
    assert!(code.contains("_root_.«Lib».«ℓ2_theorem»"));
    assert_eq!(code.matches("exact «first»").count(), 2);
    reject(&source.replace("by fact", "by second"), "scope.unknown");
    reject(
        &source.replace("lemma second", "lemma first"),
        "scope.duplicate",
    );
}

#[test]
fn instance_definitions_keep_their_dependency_annotation() {
    for (phrase, lean) in [("use", "have"), ("let", "let")] {
        let input = EXAMPLE.replace(
            "  assume proposed",
            &format!("  {phrase} instance alternatives\n  assume proposed"),
        );
        let report = mir::library::compile(&input).unwrap();
        let rows = report["mir"]["nodes"].as_array().unwrap();
        let step = rows.iter().find(|n| n["form"] == "instance").unwrap();
        assert_eq!(step["definition"], phrase == "let");
        let emitted = report["emission"]["code"].as_str().unwrap();
        assert!(emitted.contains(&format!("{lean} := _root_.«Nat».«eq_zero_or_pos»")));
        reject(
            &input.replace("instance alternatives", "instance absent"),
            "scope.unknown",
        );
    }
}
