//! Integer arithmetic in the preview. None of these local checks can verify a proof.
#![cfg(target_os = "linux")]

use lath_preview::{derive, explicit, lean_import, mir};
use serde_json::json;

const LATH: &str = include_str!("../../../docs/milestones/Integers.lath");
const LEAN: &str = include_str!("../../../docs/milestones/Integers.lean");

fn check(source: &str, expected: &str) {
    let result = derive::compile(source, "Integers.lath", 64);
    assert_eq!(result["verified"], false);
    assert_eq!(
        result["state"], expected,
        "{source} {}",
        result["diagnostics"]
    );
}

fn claim(goal: &str) -> String {
    format!("lemma checkValue\nshow {goal}\nproof\nby reflexivity\nend\n")
}

#[test]
fn written_cast_changes_which_subtraction_is_selected() {
    check(LATH, "pending");
    let result = explicit::compile(LATH, "Integers.lath");
    assert_eq!(result["diagnostics"], json!([]));
    assert_eq!(result["verified"], false);
    let graph = &result["resolution"]["mir"];
    assert_eq!(graph["extensions"], json!({"integerScalars":1}));
    let rows = graph["nodes"].as_array().unwrap();
    let operations: Vec<_> = rows
        .iter()
        .filter(|n| n["op"] == "-" || n["op"] == "↑ℤ")
        .map(|n| (&n["op"], &n["type"]))
        .collect();
    assert_eq!(
        json!(operations),
        json!([
            ["-", "ℕ"],
            ["-", "ℤ"],
            ["-", "ℤ"],
            ["↑ℤ", "ℤ"],
            ["-", "ℤ"],
            ["-", "ℕ"],
            ["↑ℤ", "ℤ"],
            ["↑ℤ", "ℤ"],
            ["-", "ℤ"],
            ["↑ℤ", "ℤ"],
            ["-", "ℤ"]
        ])
    );
    for n in rows.iter().filter(|n| n["op"] == "↑ℤ") {
        assert_eq!(n["signature"], json!(["↑ℤ", "ℕ", "ℤ"]));
    }
    lean_import::inspect(LEAN).unwrap();
    let derived = derive::compile(LATH, "Integers.lath", 64);
    let code = derived["emission"]["code"].as_str().unwrap();
    assert!(code.contains("exact _root_.lt_add_one (-((↑«n» : ℤ) - «z»))"));
}

#[test]
fn signed_arithmetic_is_checked_and_bounded() {
    for goal in [
        "(2 : ℕ) - 5 = 0",
        "(2 : ℤ) - 5 = -3",
        "-(2 : ℤ) ^ 2 = -4",
        "(-(2 : ℤ)) ^ 2 = 4",
        "(2 : ℤ) - 5 - 1 = -4",
        "(2 : ℤ) - (5 - 1) = -2",
        "(3 : ℤ) * -2 = -6",
        "-(0 : ℤ) = 0",
    ] {
        check(&claim(goal), "pending");
    }
    for goal in [
        "(2 : ℕ) - 5 = 3",
        "(2 : ℤ) - 5 = 0",
        "(↑((2 : ℕ) - 5) : ℤ) = -3",
        "(↑(2 : ℕ) : ℤ) - 5 = 0",
        "-(2 : ℤ) ^ 2 = 4",
        "(170141183460469231731687303715884105727 : ℤ) + 1 = -1",
        "(18446744073709551616 : ℤ) ^ 2 = 0",
    ] {
        check(&claim(goal), "rejected");
    }
}

#[test]
fn no_implicit_or_reverse_coercion() {
    for goal in [
        "n = z",
        "n - z = z",
        "n + z = z",
        "-n = z",
        "z = r",
        "(↑z : ℤ) = z",
        "(↑n : ℝ) = z",
        "(n : ℤ) = z",
        "(↑n : ℤ) = r",
        "(↑z : ℝ) = r",
    ] {
        let source =
            format!("lemma bad\nlet n ∈ ℕ\nlet z ∈ ℤ\nlet r ∈ ℝ\nshow {goal}\nproof\nby ?gap\nend");
        let result = mir::resolve(&source, "Bad").unwrap();
        assert!(
            result["diagnostics"]
                .as_array()
                .unwrap()
                .iter()
                .any(|d| d["code"] == "type.mismatch"),
            "{goal}: {}",
            result["diagnostics"]
        );
    }
    let mixed = "lemma mixed\nlet n ∈ ℕ\nlet z ∈ ℤ\nshow n - z = z\nproof\nby ?gap\nend";
    let graph = mir::resolve(mixed, "Mixed").unwrap();
    assert!(graph["diagnostics"].as_array().unwrap().iter().any(|d| {
        d["code"] == "type.mismatch" && d["op"] == "-" && d["actual"] == json!(["ℕ", "ℤ"])
    }));
    for (domain, value) in [("ℕ", 3), ("ℤ", 0)] {
        let bad = claim(&format!("(2 : {domain}) - 5 = {value}"));
        let graph = mir::resolve(&bad, "Wrong").unwrap();
        assert!(graph["diagnostics"].as_array().unwrap().iter().any(|d| {
            d["code"] == "proof.reflexivity"
                && d["message"]
                    .as_str()
                    .is_some_and(|text| text.contains(domain))
        }));
    }
    check(&claim("2 - 5 = 0"), "rejected");
    check(&claim("(↑(2 : ℕ) : ℤ) = (2 : ℤ)"), "pending");
}
