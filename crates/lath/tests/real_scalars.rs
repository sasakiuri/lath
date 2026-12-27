//! Public scalar exercises. Lowering never earns a verified verdict.
#![cfg(target_os = "linux")]

use lath_preview::{derive, lean_import, mir};
use serde_json::json;

const ENVELOPE: &str = include_str!("../../../docs/milestones/HalfEnvelope.lath");
const SQUARE: &str = include_str!("../../../docs/milestones/SquareBound.lath");

fn reject(input: &str, code: &str) {
    let result = derive::compile(input, "Controls", 64);
    assert_eq!(result["verified"], false);
    assert_eq!(result["state"], "rejected");
    let issues = result["diagnostics"].as_array().unwrap();
    assert!(issues.iter().any(|d| d["code"] == code), "{issues:?}");
}

#[test]
fn lowering_preserves_order_visibility_and_names() {
    for (input, name) in [
        (ENVELOPE, "OAI.ExactModuli.half_envelope"),
        (SQUARE, "IspMinimal.le_of_sq_le"),
    ] {
        let result = derive::compile(input, "Controls", 64);
        assert_eq!(result["diagnostics"], json!([]));
        assert_eq!(result["state"], "pending");
        assert_eq!(result["verified"], false);
        let graph = &result["resolution"]["mir"];
        assert_eq!(graph["extensions"], json!({"realScalars": 1}));
        assert_eq!(result["emission"]["names"], json!([name]));
        let code = result["emission"]["code"].as_str().unwrap();
        if input == SQUARE {
            assert!(code.contains("«IspMinimal».«le_of_sq_le» : (∀ {«a» : ℝ} {«b» : ℝ} («hb»"));
            assert!(code.contains("_root_.abs_le_of_sq_le_sq «h» «hb»"));
        } else {
            assert!(code.contains("«OAI».«ExactModuli».«half_envelope» : (∀ («t» : ℝ)"));
            assert_eq!(code.matches("· intro").count(), 2);
        }
    }
    let old = "lemma reflexive\nlet x ∈ ℝ\nshow x = x\nproof\nby reflexivity\nend\n";
    assert!(mir::resolve(old, "Old").unwrap()["mir"]
        .get("extensions")
        .is_none());
}

#[test]
fn scalar_rules_fail_on_wrong_premises_or_goals() {
    for (old, new) in [
        (
            "nonpositive difference below",
            "nonnegative difference below",
        ),
        (
            "nonnegative difference above",
            "nonpositive difference above",
        ),
        ("left maximum sign", "right maximum sign"),
        ("right maximum sign", "left maximum sign"),
        ("adding on the left sign", "adding on the left inner"),
        ("halving both sides sums", "halving both sides sign"),
        ("substitution regroup", "substitution neutral"),
        ("reversing equality first", "reversing equality second"),
        ("division of a difference", "regrouping a difference"),
        ("regrouping a difference", "division of a difference"),
        ("t + t) / 2 = t by", "t + t) / 3 = t by"),
        ("(2 : ℝ) / 2 = 1", "(2 : ℝ) / 2 = 0"),
        ("t ≤ 2 ∨ 2 ≤ t", "t ≤ 2 ∨ 3 ≤ t"),
    ] {
        assert!(ENVELOPE.contains(old));
        reject(&ENVELOPE.replacen(old, new, 1), "proof.scalar");
    }
    reject(&SQUARE.replace("|a|", "|b|"), "proof.absolute_value");
    reject(&SQUARE.replace("0 ≤ b", "0 ≤ a"), "proof.nonnegative_bound");
    reject(&SQUARE.replace("h hb", "hb h"), "proof.nonnegative_bound");
    reject(&SQUARE.replace("h hb", "h missing"), "scope.unbound");
}

#[test]
fn real_operators_require_real_operands() {
    for term in ["|n|", "n - (1 : ℝ)", "n / 2", "max(n, 0)", "max 0 n"] {
        reject(
            &format!("lemma wrong\nlet n ∈ ℕ\nshow {term} = n\nproof\nby reflexivity\nend\n"),
            "type.mismatch",
        );
    }
    reject(&SQUARE.replace("a, b ∈ ℝ", "a, b : Prop"), "syntax.invalid");
    reject(
        &SQUARE.replace("IspMinimal.", "IspMinimal.."),
        "syntax.invalid",
    );
}

#[test]
fn imported_evidence_is_closed_and_branch_local() {
    let src = "import Mathlib.Data.Real.Basic\n\ntheorem Demo.split (x y : ℝ) : x = x := by
  have eq : x = x := by rfl
  have same : x + y = x + y := by rw [eq]
  have total : x ≤ y ∨ y ≤ x := le_total _ _
  apply Or.elim total
  · intro lower
    have selected : max x y = y := max_eq_right lower
    exact eq
  · intro upper
    have selected : max x y = x := max_eq_left upper
    exact eq\n";
    assert!(lean_import::inspect(src).is_ok());
    for (old, new) in [
        ("[eq]", "[eq, eq]"),
        ("[eq]", "[same]"),
        ("[eq]", "[add_comm]"),
        ("by rw [eq]", "by simp"),
        ("by rw [eq]", "by rw [eq] at *"),
        ("le_total _ _", "le_total _ _ _"),
        ("Or.elim", "Classical.byCases"),
        ("max_eq_left upper", "max_eq_left lower"),
        ("max_eq_left upper", "max_eq_left selected"),
        ("· intro upper", "· intro total"),
        ("· intro lower", "· intro lower unsafe"),
        ("Demo.split", "Demo..split"),
        ("Demo.split", "Demo.unsafe"),
    ] {
        assert!(
            lean_import::inspect(&src.replace(old, new)).is_err(),
            "{new}"
        );
    }
}
