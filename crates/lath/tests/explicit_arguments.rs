//! Fully applied project terms use the common document grammar.

use lath_preview::{mir, parser};

const SOURCE: &str = include_str!("../../../tests/formal/Explicit.lath");
const FAMILY: &str = include_str!("../../../tests/formal/Family.lath");

#[test]
fn imports_only_emits_no_extra_commands() {
    let source = include_str!("../../../tests/formal/ImportsOnly.lath");
    let report = accept(source);
    assert_eq!(report["mir"]["version"], 3);
    assert_eq!(report["mir"]["extensions"]["explicitImports"], 1);
    for k in ["levels", "declarations", "expressions"] {
        assert_eq!(report["mir"][k], serde_json::json!([]));
    }
    assert_eq!(report["emission"]["names"], serde_json::json!([]));
    assert_eq!(
        report["emission"]["code"],
        include_str!("../../../tests/formal/ImportsOnly.lean")
    );
    assert!(parser::parse(source, "document").unwrap().complete);
    reject(&source.replace("imports only", ""), "syntax.invalid");
    reject(
        &source.replace("imports only", "explicit arguments"),
        "syntax.invalid",
    );
    reject(&source.replace("List.Basic", "Nat.Basic"), "module.import");
    reject(
        &source.replace("List.Basic", "List.Basic\nimport Examples.ImportsOnly"),
        "module.import",
    );
    reject(&format!("{source}use Nat as N\n"), "syntax.invalid");
}

#[test]
fn one_constructor_produces_three_kernel_names() {
    let r = accept(FAMILY);
    let mir = &r["mir"];
    assert_eq!(mir["version"], 2);
    let family = &mir["families"][0];
    assert_eq!(family["declaration"], 0);
    assert_eq!(
        family["names"],
        serde_json::json!(["Examples.Point", "Examples.Point.mk", "Examples.Point.rec"])
    );
    for (i, alias) in ["Point", "pair", "eliminate"].iter().enumerate() {
        let origin = &family["origins"][i];
        let lo = origin[0].as_u64().unwrap() as usize;
        let hi = origin[1].as_u64().unwrap() as usize;
        assert_eq!(&FAMILY[lo..hi], *alias);
        assert_eq!(r["emission"]["names"][i], family["names"][i]);
    }
    assert_eq!(mir["declarations"][0][5], 1);
    assert_eq!(mir["declarations"].as_array().unwrap().len(), 3);
    assert_eq!(r["emission"]["names"].as_array().unwrap().len(), 5);
    assert_eq!(accept(SOURCE)["mir"]["version"], 1);
}

#[test]
fn family_levels_are_bound_in_both_signatures_and_checked_at_uses() {
    let source = include_str!("../../../tests/formal/Box.lath");
    let r = accept(source);
    assert_eq!(r["mir"]["extensions"]["explicitFamilies"], 2);
    assert_eq!(r["mir"]["declarations"][0][2], serde_json::json!(["v"]));
    assert_eq!(r["mir"]["declarations"][0][5], 1);
    for (old, new) in [
        ("Box{v}(A)", "Box(A)"),
        ("wrap{v}(A, x)", "wrap{0, v}(A, x)"),
        ("eliminate{higher(v), v}", "eliminate{v}"),
        ("higher(v)", "higher(missing)"),
    ] {
        reject(&source.replace(old, new), "scope.universe");
    }
    reject(
        &source.replace("{v} parameters", "{v, v} parameters"),
        "scope.duplicate",
    );
}

#[test]
fn no_unbound_family_or_manuscript_supplied_recursor() {
    reject(
        &FAMILY.replace("parameters 1", "parameters 257"),
        "scope.limit",
    );
    reject(
        &FAMILY.replace("constructor pair", "constructor Point"),
        "scope.duplicate",
    );
    reject(
        &FAMILY.replace("recursor eliminate", "recursor pair"),
        "scope.duplicate",
    );
    reject(
        &FAMILY.replace("∀ (A : Type), Type", "∀ (A : Type), Point(A)"),
        "scope.unknown",
    );
    reject(
        &FAMILY.replace("∀ (y : A), Point(A)", "∀ (y : A), pair(A)"),
        "scope.unknown",
    );
    reject(
        &FAMILY.replace("recursor eliminate", "recursor eliminate by same"),
        "syntax.invalid",
    );
    reject(
        &FAMILY.replace("Examples.first", "Examples.Point.rec"),
        "module.reference",
    );
}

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

#[test]
fn quoted_term_is_data_even_when_it_contains_syntax() {
    let source = include_str!("../../../tests/formal/Literal.lath");
    let r = accept(source);
    let mir = &r["mir"];
    assert_eq!(mir["version"], 4);
    assert_eq!(mir["extensions"], serde_json::json!({"explicitStrings":1}));
    let strings: Vec<_> = mir["expressions"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .filter(|(_, row)| row[0] == "string")
        .collect();
    assert_eq!(strings.len(), 1);
    let (i, row) = strings[0];
    assert_eq!(row[1], "ζ₀ \"term\" \\ -- #check");
    let span = &mir["termOrigins"][i];
    let lo = span[0].as_u64().unwrap() as usize;
    let hi = span[1].as_u64().unwrap() as usize;
    assert_eq!(&source[lo..hi], serde_json::to_string(&row[1]).unwrap());
    assert_eq!(
        r["emission"]["names"],
        serde_json::json!(["Examples.label", "Examples.labelValue"])
    );
    let quote = &source[lo..hi];
    for invalid in ["\"\\n\"", "\"raw\nline\"", "\"missing"] {
        reject(&source.replacen(quote, invalid, 1), "syntax.invalid");
    }
    for value in ["", "123", "sorry", "__LATH_ARGUMENTS__"] {
        let data = serde_json::to_string(&value).unwrap();
        let other = accept(&source.replace(quote, &data));
        assert!(other["mir"]["expressions"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(["string", value])));
    }
    let together = FAMILY.replace(
        "explicit arguments",
        "explicit arguments\nuse String as Text",
    ) + "\ndefine text as \"Examples.text\"\n  type Text\n  value \"p\"\nend\n";
    let mixed = accept(&together);
    assert_eq!(mixed["mir"]["version"], 4);
    assert_eq!(
        mixed["mir"]["extensions"],
        serde_json::json!({"explicitFamilies":1, "explicitStrings":1})
    );
    assert_eq!(
        mixed["mir"]["families"],
        accept(together.split("\ndefine text").next().unwrap())["mir"]["families"]
    );
}

fn accept(source: &str) -> serde_json::Value {
    let result = mir::explicit::compile(source).unwrap();
    assert_eq!(result["diagnostics"], serde_json::json!([]), "{source}");
    assert_eq!(result["state"], "pending");
    assert_eq!(result["complete"], true);
    assert_eq!(result["verified"], false);
    assert_eq!(result["mir"]["verified"], false);
    result
}

fn reject(source: &str, code: &str) {
    let r = mir::explicit::compile(source).unwrap();
    assert_eq!(r["diagnostics"][0]["code"], code, "{source}");
    assert_eq!(r["verified"], false);
    assert_eq!(r["complete"], false);
    assert!(r["mir"].is_null() && r["emission"].is_null());
}

#[test]
fn dependent_type_and_reflexivity_have_ordered_arguments() {
    use serde_json::json;
    let first = accept(SOURCE);
    let view = &first["mir"];
    assert_eq!(view["levels"], json!(["u"]));
    assert_eq!(view["unit"], "Examples.Explicit");
    assert_eq!(
        first["emission"]["names"],
        json!(["Examples.identity", "Examples.fixed"])
    );
    assert_eq!(
        view["declarations"][0],
        json!([
            "define",
            "Examples.identity",
            ["u"],
            6,
            3,
            null,
            "default",
            false,
            false,
            null
        ])
    );
    let terms = view["expressions"].as_array().unwrap();
    assert_eq!(terms[3], json!(["function", "X", "implicit", 2, 1]));
    assert_eq!(terms[6], json!(["forall", "X", "implicit", 2, 5]));
    assert_eq!(terms[7], json!(["reference", "Eq.refl", [0]]));
    assert_eq!(terms[8], json!(["apply", 7, 4]));
    assert_eq!(terms[9], json!(["apply", 8, 0]));
    assert_eq!(terms[4], json!(["variable", 1]));
    assert_eq!(terms[0], json!(["variable", 0]));
    assert_eq!(view["termOrigins"].as_array().unwrap().len(), terms.len());
    for origin in view["termOrigins"].as_array().unwrap() {
        let begin = origin[0].as_u64().unwrap() as usize;
        let end = origin[1].as_u64().unwrap() as usize;
        assert!(!SOURCE[begin..end].trim().is_empty());
    }
    let inline = SOURCE
        .replace(
            "  abbreviate same(X, x) = Equal{u}(X, identity{u}(X, x), x)\n",
            "",
        )
        .replace("same(X, x)", "Equal{u}(X, identity{u}(X, x), x)");
    let second = accept(&inline);
    assert_ne!(view["revision"], second["mir"]["revision"]);
    assert_eq!(first["emission"], second["emission"]);
}

fn small(body: &str) -> String {
    format!("module Example\nimport Basic\nexplicit arguments\nuse F as F\nuse T as T\ndefine test as \"A.test\"\ntype T\n{body}\nend\n")
}

#[test]
fn capture_free_renaming_under_binders_and_let_values() {
    let expanded = small("value (x : T) ↦ (y : T) ↦ (z : T) ↦ let t : T = x in F(z, y, x, t)");
    let short = small(
        "abbreviate helper(b, a) = (z : T) ↦ let t : T = a in F(z, b, a, t)
    abbreviate flipped(x, y) = helper(y, x)
    value (x : T) ↦ (y : T) ↦ flipped(x, y)",
    );
    assert_eq!(accept(&expanded)["emission"], accept(&short)["emission"]);
    let wrong = short.replace("helper(y, x)", "helper(x, y)");
    assert_ne!(accept(&wrong)["emission"], accept(&short)["emission"]);
    let repeated = small(
        "abbreviate twice(x) = F(x, x)
    value (x : T) ↦ (y : T) ↦ F(twice(x), twice(y))",
    );
    assert_eq!(
        accept(&repeated)["emission"],
        accept(&small("value (x : T) ↦ (y : T) ↦ F(F(x, x), F(y, y))"))["emission"]
    );
}

#[test]
fn unsafe_names_missing_premises_and_self_references_fail_closed() {
    for (old, new, code) in [
        (
            "import Mathlib",
            "import Examples.Explicit",
            "module.import",
        ),
        ("Eq.refl as", "Examples.fixed as", "module.reference"),
        ("Eq.refl as", "sorryAx as", "module.reference"),
        ("Eq.refl as", "\"X.01.c\" as", "module.reference"),
        ("Eq.refl as", "\"X.α #eval\" as", "module.reference"),
        ("Eq.refl as", "\"X.α\\\".p\" as", "module.reference"),
        (
            "(x : X) ↦ reflexive",
            "(y : X) ↦ reflexive",
            "scope.unknown",
        ),
        ("reflexive{u}", "fixed{u}", "scope.unknown"),
        ("identity{u}", "identity", "scope.universe"),
        ("identity{u}", "identity{v}", "scope.universe"),
        ("∀ (x : X), same(X, x)", "∀ (x : X), same(x)", "scope.arity"),
        (
            "∀ (x : X), same(X, x)",
            "∀ (x : X), same(x, x)",
            "scope.duplicate",
        ),
        (
            "∀ (x : X), same(X, x)",
            "∀ (x : X), same(X, identity{u}(X, x))",
            "scope.variable",
        ),
        ("∀ (x : X), same(X, x)", "∀ (x : X), X", "scope.unused"),
        ("as Equal", "as identity", "scope.duplicate"),
        (
            "explicit arguments",
            "explicit arguments\nuse Eq as other",
            "module.reference",
        ),
        (
            "fixed\"{u}",
            "fixed\"{u} abbreviation",
            "declaration.attribute",
        ),
        (
            "fixed\"{u}",
            "fixed\"{u} simplify simplify",
            "declaration.attribute",
        ),
    ] {
        reject(&SOURCE.replace(old, new), code);
    }
    reject(&small("value let x : T = x in x"), "scope.unknown");
    reject(&small("value (x : x) ↦ x"), "scope.unknown");
    reject(&small("value by Lean exact T"), "syntax.invalid");
}

#[test]
fn projection_local_evidence_levels_and_declaration_attributes() {
    use serde_json::json;
    let source = small("value (strict pair as \"π\" : T) ↦ have a : T = project(F, 1, pair) in a")
        .replace(
            "A.test\"",
            "_private.Example.0.A.test\"{u} protected unfolding 7 reduction reducible",
        )
        .replace("type T", "type Sort{dependentMax(higher(u), max(0, 1))}");
    let result = accept(&source);
    let terms = result["mir"]["expressions"].as_array().unwrap();
    assert!(terms.iter().any(|t| t[0] == "project" && t[2] == 1));
    assert!(terms.iter().any(|t| t[0] == "local" && t[2] == true));
    assert!(terms
        .iter()
        .any(|t| t[0] == "function" && t[1] == "π" && t[2] == "strict"));
    assert_eq!(
        result["mir"]["levels"],
        json!([
            "u",
            ["higher", 0],
            0,
            1,
            ["max", 2, 3],
            ["dependentMax", 1, 4]
        ])
    );
    let decl = &result["mir"]["declarations"][0];
    assert_eq!(decl[5], 7);
    assert_eq!(decl[6], "reducible");
    assert_eq!(decl[7], true);
}

#[test]
fn natural_literals_remain_literals_and_comments_are_inert() {
    let input = small("value F(2)");
    let original = accept(&input);
    let changed = accept(&format!("-- import Shadow\n-- #eval 1\n{input}"));
    assert_eq!(original["emission"], changed["emission"]);
    let code = original["emission"]["code"].as_str().unwrap();
    assert!(code.contains("return .lit (.natVal n)"));
    assert!(!code.contains("Shadow"));
    assert_eq!(code.matches("run_meta").count(), 1);
    assert!(original["mir"]["expressions"]
        .as_array()
        .unwrap()
        .contains(&serde_json::json!(["natural", "2"])));
    reject(&small("value 02"), "expression.number");
    reject(&small("value Sort{1025}"), "scope.limit");
    reject(
        &small("value project(F, 4294967296, T)"),
        "expression.number",
    );
}

#[test]
fn a_long_chain_is_shared_and_has_no_extra_declarations() {
    let mut body = String::from("abbreviate copy0(x) = F(x, x)\n");
    for i in 1..1200 {
        body.push_str(&format!("abbreviate copy{i}(x) = copy{}(x)\n", i - 1));
    }
    body.push_str("value (x : T) ↦ copy1199(x)");
    let expected = accept(&small("value (x : T) ↦ F(x, x)"));
    assert_eq!(accept(&small(&body))["emission"], expected["emission"]);
}
