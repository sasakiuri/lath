//! Directed substitution must be a scoped, typed, single-site proof.
#![cfg(target_os = "linux")]

use lath_preview::{derive, lean_import, mir};
use serde_json::{json, Value};

const SOURCE: &str = "lemma change\n  let x, y ∈ ℕ\n  assume h : x = y\n  show x + x = x + y\nproof\n  by substitution using h at occurrence 2\nend\n";

fn compile(source: &str) -> Value {
    let r = derive::compile(source, "Public", 64);
    assert_eq!(r["diagnostics"], json!([]), "{source}");
    assert_eq!(r["state"], "pending");
    assert_eq!(r["verified"], false);
    r
}

fn reject(source: &str, code: &str) {
    let r = derive::compile(source, "Public", 64);
    assert_eq!(r["state"], "rejected", "{source}");
    assert_eq!(r["verified"], false);
    let issues = r["diagnostics"].as_array().unwrap();
    assert!(issues.iter().any(|e| e["code"] == code), "{issues:?}");
}

// Start the importer with an independent, binder-style header. The
// conversion service checks the quantified export and this presentation
// against each other after executing them in separate Lean requests.
fn inspect_body(code: &str, header: &str) {
    let (_, body) = code.split_once("\n  intro ").unwrap();
    let (_, steps) = body.split_once('\n').unwrap();
    let src = format!("import Mathlib.Data.Real.Basic\n\ntheorem useEq {header} := by\n{steps}");
    lean_import::inspect(&src).unwrap_or_else(|err| panic!("{err:?}\n{src}"));
}

#[test]
fn both_directions_and_positions_use_the_named_identity() {
    for domain in ["ℕ", "ℝ"] {
        for op in ["+", "*"] {
            for (from, to, direction, arrow) in
                [("x", "y", "", ""), ("y", "x", " in reverse", "← ")]
            {
                for (index, a, b) in [(1, to, from), (2, from, to)] {
                    let input = format!(
                        "lemma change\nlet x, y ∈ {domain}\nassume h : x = y\nassume k : x = y\nshow {from} {op} {from} = {a} {op} {b}\nproof\nby substitution using k{direction} at occurrence {index}\nend\n"
                    );
                    let result = compile(&input);
                    let r = &result["resolution"];
                    assert_eq!(r["mir"]["extensions"], json!({"directedEquality":1}));
                    let goal = &r["obligations"][0];
                    let site = &goal["replacement"];
                    assert_eq!(site["count"], 2);
                    assert_eq!(site["domain"], domain);
                    assert_eq!(site["occurrence"], index);
                    assert_eq!(site["path"], json!([index - 1]));
                    assert_eq!(site["equality"], goal["context"][3]);
                    assert_eq!(site["result"], goal["goal"][3]);
                    let left = input.find("show ").unwrap() + "show ".len();
                    let pos = left + 4 * (index - 1);
                    assert_eq!(site["span"], json!([pos, pos + 1]));
                    let code = result["emission"]["code"].as_str().unwrap();
                    assert!(code.contains(&format!("by rw (occs := .pos [{index}]) [{arrow}«k»]")));
                    inspect_body(
                        code,
                        &format!(
                            "(x y : {domain}) (h k : x = y) : {from} {op} {from} = {a} {op} {b}"
                        ),
                    );
                }
            }
        }
    }
}

#[test]
fn positions_in_links_facts_and_left_folds() {
    let compound = SOURCE
        .replace("h : x = y", "h : x + x = y")
        .replace("x + x = x + y", "x + x + x = y + x")
        .replace(" at occurrence 2", "");
    let r = compile(&compound);
    let site = &r["resolution"]["obligations"][0]["replacement"];
    let start = compound.find("show ").unwrap() + 5;
    assert_eq!(site["span"], json!([start, start + 5]));
    assert_eq!(site["count"], 1);
    let nested = SOURCE.replace("x + x = x + y", "(x + x) * x = (x + y) * x");
    let r = compile(&nested);
    let site = &r["resolution"]["obligations"][0]["replacement"];
    assert_eq!(site["path"], json!([0, 1]));
    assert_eq!(site["count"], 3);
    let link = SOURCE.replace("  by", "  calculation\n    x + x = x + y by");
    let local = SOURCE
        .replace("  by", "  have localFact : x + x = x + y by")
        .replace("\nend", "\n  by localFact\nend");
    for src in [link, local] {
        let result = compile(&src);
        let site = &result["resolution"]["obligations"][0]["replacement"];
        let start = src.rfind("x + x").unwrap() + 4;
        assert_eq!(site["span"], json!([start, start + 1]));
        let lean = result["emission"]["code"].as_str().unwrap();
        inspect_body(lean, "(x y : ℕ) (h : x = y) : x + x = x + y");
    }
}

#[test]
fn ambiguous_capturing_and_other_invalid_steps() {
    for (old, new, error) in [
        (" at occurrence 2", "", "proof.replacement_ambiguous"),
        ("occurrence 2", "occurrence 1", "proof.replacement_result"),
        (
            "occurrence 2",
            "occurrence 0",
            "proof.replacement_occurrence",
        ),
        (
            "occurrence 2",
            "occurrence 02",
            "proof.replacement_occurrence",
        ),
        (
            "occurrence 2",
            "occurrence 3",
            "proof.replacement_occurrence",
        ),
        ("x + y", "y + y", "proof.replacement_result"),
        ("using h", "using missing", "scope.unbound"),
        ("x = y\n", "x ≤ y\n", "proof.replacement_equality"),
        ("x = y\n", "x = x\n", "proof.replacement_context"),
        ("x + x", "x * x", "proof.replacement_result"),
        ("x + x", "y + y", "proof.replacement_occurrence"),
        (
            "using h",
            "using h in reverse",
            "proof.replacement_occurrence",
        ),
    ] {
        reject(&SOURCE.replace(old, new), error);
    }
    let capture = SOURCE
        .replace("show x", "show ∀ y : ℕ, x")
        .replace("proof\n", "proof\n  take y\n");
    reject(&capture, "scope.capture");
    let escaped = SOURCE.replace("  by substitution using h", "  have t : x = y\n  proof\n    have k : x = y by h\n    by k\n  end\n  by substitution using k");
    reject(&escaped, "scope.unbound");
    let old = SOURCE
        .replace('ℕ', "ℝ")
        .replace("x + x = x + y", "x + x = y + y")
        .replace("using h at occurrence 2", "h");
    assert_eq!(
        mir::resolve(&old, "Old").unwrap()["mir"]["extensions"],
        json!({"realScalars":1})
    );
    assert!(compile(&old)["emission"]["code"]
        .as_str()
        .unwrap()
        .contains("by rw [ «h» ]"));
}

#[test]
fn import_permits_one_closed_configuration() {
    let src = "import Mathlib.Data.Real.Basic\n\ntheorem useEq (x y : ℕ) (h : x = y) : x + x = x + y := by rw (occs := .pos [2]) [h]\n";
    assert!(lean_import::inspect(src).is_ok());
    for (before, after) in [
        ("[2]", "[0]"),
        ("[2]", "[2, 1]"),
        ("[2]", "[h]"),
        ("[2]", "[02]"),
        (".pos", ".neg"),
        ("occs", "config"),
        ("[h]", "[unknown]"),
        ("[h]", "[h, h]"),
        ("[h]", "[← h] at *"),
        ("[h]", "[add_comm]"),
        ("[h]", "[h] rfl"),
    ] {
        assert!(
            lean_import::inspect(&src.replace(before, after)).is_err(),
            "{after}"
        );
    }
}
