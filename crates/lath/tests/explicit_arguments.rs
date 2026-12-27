//! Fully applied project terms use the common document grammar.

use lath_preview::{mir, parser};

const SOURCE: &str = include_str!("../../../tests/formal/Explicit.lath");

#[test]
fn belongs_to_an_external_environment() {
    for input in [SOURCE.to_owned(), SOURCE.replace('\n', "\r\n")] {
        let tree = parser::parse(&input, "document").unwrap();
        assert!(tree.complete);
        assert!(!tree.verified);
        assert!(tree.syntax.iter().any(|s| s.kind == "explicitModule"));
        let result = mir::resolve(&input, "Examples.Explicit").unwrap();
        assert_eq!(result["diagnostics"][0]["code"], "module.environment");
        assert_eq!(result["verified"], false);
        assert!(result["mir"].is_null());
    }
}

#[test]
fn every_body_must_be_a_complete_term() {
    for invalid in [
        SOURCE.replace(
            "by (implicit X : Sort{u}) ↦ (x : X) ↦ reflexive{u}(X, x)",
            "by Lean exact x",
        ),
        SOURCE.replace("reflexive{u}(X, x)", "_"),
        SOURCE.replace("reflexive{u}(X, x)", "sorry"),
        SOURCE.replace("x : X", "x :"),
        SOURCE.replace("value (implicit", "value (implicit :"),
        SOURCE.replace("same(X, x) =", "same(X, _) ="),
        SOURCE.replace("identity{u}(X, x)", "identity{u}(X, )"),
    ] {
        assert!(
            !parser::parse(&invalid, "document").unwrap().complete,
            "{invalid}"
        );
    }
}
