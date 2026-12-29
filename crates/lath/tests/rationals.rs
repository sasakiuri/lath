//! Local checks on fractions never confer verification.
#![cfg(target_os = "linux")]

use lath_preview::{derive, lean_import, mir};
use serde_json::{json, Value};

const LATH: &str = include_str!("../../../docs/milestones/Rationals.lath");
const LEAN: &str = include_str!("../../../docs/milestones/Rationals.lean");

fn source(context: &str, goal: &str, reason: &str) -> String {
    format!("lemma value\n{context}show {goal}\nproof\nby {reason}\nend\n")
}

fn compile(source: &str, state: &str) -> Value {
    let result = derive::compile(source, "Rationals.lath", 64);
    assert_eq!(result["verified"], false);
    assert_eq!(
        result["state"], state,
        "{source}: {}",
        result["diagnostics"]
    );
    result
}

fn has(report: &Value, code: &str) -> bool {
    report["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["code"] == code)
}

#[test]
fn preserve_written_fractions_and_normalize_signs_exactly() {
    let result = compile(LATH, "pending");
    let graph = &result["resolution"]["mir"];
    assert_eq!(
        graph["extensions"],
        json!({"integerScalars":1,"rationalScalars":1})
    );
    let rows = graph["nodes"].as_array().unwrap();
    let literals: Vec<_> = rows.iter().filter_map(|n| n.get("fraction")).collect();
    assert_eq!(literals.len(), 7);
    assert_eq!(literals[3], &json!({"written":["2","4"],"value":["1","2"]}));
    assert_eq!(
        literals[5],
        &json!({"written":["3","-6"],"value":["-1","2"]})
    );
    assert_eq!(
        literals[6],
        &json!({"written":["-1","2"],"value":["-1","2"]})
    );
    let quotients = rows
        .iter()
        .filter(|n| n["op"] == "/" && n.get("fraction").is_none());
    assert_eq!(quotients.count(), 1);
    let text = result["emission"]["code"].as_str().unwrap();
    for name in ["Rat.divInt_add_divInt", "Rat.divInt_eq_iff", "div_self"] {
        assert!(text.contains(name));
    }
    lean_import::inspect(LEAN).unwrap();
    for change in ["admit", "by decide", "rfl rfl", "sorry"] {
        assert!(lean_import::inspect(&LEAN.replacen("of_decide_eq_true rfl", change, 1)).is_err());
    }
}

#[test]
fn cancellation_is_tied_to_the_denominator() {
    let context = "let x, y ∈ ℚ\nassume h : x ≠ 0\n";
    compile(&source(context, "x / x = 1", "cancellation h"), "pending");
    for goal in ["y / y = 1", "x / y = 1", "x / x = 0", "x / x = 2"] {
        compile(&source(context, goal, "cancellation h"), "rejected");
    }
    for premise in ["x = 0", "x ≠ 1", "0 ≠ x"] {
        compile(
            &source(
                &context.replace("x ≠ 0", premise),
                "x / x = 1",
                "cancellation h",
            ),
            "rejected",
        );
    }
    let open = source("let x ∈ ℚ\n", "x / x = 1", "cancellation");
    let pending = compile(&open, "incomplete");
    assert!(has(&pending, "proof.nonzero_required"));
    let entry = &pending["resolution"]["obligations"][0];
    let den = &entry["goal"][2][3];
    assert_eq!(
        entry["required"],
        json!(["≠", "Prop", den, ["number", "ℚ", "0"]])
    );
    assert!(pending["emission"].is_null());
}

#[test]
fn real_quotients_keep_the_denominator_and_cast_domain() {
    let lath = include_str!("../../../docs/milestones/RealDivision.lath");
    let lean = include_str!("../../../docs/milestones/RealDivision.lean");
    let report = compile(lath, "pending");
    let text = report["emission"]["code"].as_str().unwrap();
    for head in [
        "Rat.cast",
        "div_mul_cancel₀",
        "ne_of_gt",
        "div_zero",
        "mul_zero",
    ] {
        assert!(text.contains(head), "missing {head} in {text}");
    }
    assert!(text.contains("_root_.MulZeroClass.mul_zero"));
    lean_import::inspect(lean).unwrap();
    for invalid in [
        lean.replace("div_mul_cancel₀ _ h", "div_mul_cancel₀ _ T h"),
        lean.replace("ne_of_gt h", "ne_of_gt"),
        lean.replace("congrArg Rat.cast h", "congrArg Nat.cast h"),
        lean.replace("mul_zero _", "mul_zero _ _"),
    ] {
        assert!(lean_import::inspect(&invalid).is_err());
    }
    for changed in [
        lath.replace("S ≠ 0", "T ≠ 0"),
        lath.replace("0 < S", "0 ≤ S"),
        lath.replace("* S = T", "* T = T"),
        lath.replace("* S = T", "* S = S"),
        lath.replace("T / 0 = 0", "T / 0 = T"),
        lath.replace("* 0 = 0", "* 0 = T"),
        lath.replace("h : x = y", "h : y = x"),
        lath.replace("let x, y ∈ ℚ", "let x, y ∈ ℕ"),
    ] {
        compile(&changed, "rejected");
    }
    for phrase in ["cancelling denominator", "cancelling positive denominator"] {
        for d in ["S", "(S + T)", "0"] {
            let goal = format!("(T / {d}) * {d} = T");
            let open = compile(&source("let T, S ∈ ℝ\n", &goal, phrase), "incomplete");
            let row = &open["resolution"]["obligations"][0];
            assert!(has(&open, "proof.nonzero_required"));
            assert_eq!(
                row["required"],
                json!(["≠", "Prop", row["goal"][2][2][3], ["number", "ℝ", "0"]])
            );
            assert!(open["emission"].is_null());
        }
    }
}

#[test]
fn closed_calculations_fail_on_false_goals_and_zero_denominators() {
    for goal in [
        "(1 : ℚ) / 0 = 0",
        "(0 : ℚ) / 0 = 1",
        "(2 : ℚ) / (-0) = 3",
        "1 / (00 : ℚ) = 0",
    ] {
        let r = compile(&source("", goal, "?gap"), "rejected");
        assert!(
            has(&r, "fraction.zero_denominator"),
            "{goal}: {}",
            r["diagnostics"]
        );
    }
    compile(
        &source("let x ∈ ℚ\n", "x / 0 = x / 0", "reflexivity"),
        "pending",
    );
    compile(
        &source("", "(1 : ℝ) / 0 = (1 : ℝ) / 0", "reflexivity"),
        "pending",
    );
    for wrong in [
        LATH.replace("1 / 6", "1 / 7"),
        LATH.replace("(-6)", "6"),
        LATH.replace("common denominators", "cross multiplication"),
        LATH.replace("↑z : ℚ", "z : ℚ"),
        LATH.replace("z ∈ ℤ", "z ∈ ℕ"),
        LATH.replace("↑z : ℚ", "↑z : ℝ"),
    ] {
        compile(&wrong, "rejected");
    }
    let large = "(9007199254740993 : ℚ) / 9007199254740992 = 1 / 1";
    compile(&source("", large, "cross multiplication"), "rejected");
    let too_large = "(170141183460469231731687303715884105728 : ℚ) / 1 = 1";
    let result = compile(&source("", too_large, "?gap"), "rejected");
    assert!(has(&result, "fraction.range"));
    let limit = "(170141183460469231731687303715884105727 : ℚ) / 1 + 1 / 1 = 1 / 1";
    assert!(has(
        &compile(&source("", limit, "common denominators"), "incomplete"),
        "scope.limit"
    ));
}

#[test]
fn reject_mixed_operands_and_accidental_casts() {
    let context = "let n ∈ ℕ\nlet z ∈ ℤ\nlet r ∈ ℝ\nlet x ∈ ℚ\n";
    for goal in [
        "n = x",
        "z / x = x",
        "x + r = x",
        "(↑n : ℚ) = x",
        "(↑x : ℚ) = x",
        "(↑z : ℝ) = r",
        "(↑x : ℤ) = z",
        "x = r",
    ] {
        let result = mir::resolve(&source(context, goal, "?reason"), "Mixed").unwrap();
        assert!(has(&result, "type.mismatch"), "{goal}");
    }
}
