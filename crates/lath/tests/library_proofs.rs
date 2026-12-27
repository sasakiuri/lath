//! A project import has no authority in the standalone proof environment.

use lath_preview::{mir, parser};

const EXAMPLE: &str = include_str!("../../../tests/formal/Alternatives.lath");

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
