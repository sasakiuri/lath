//! A project import has no authority in the standalone proof environment.

use lath_preview::{mir, parser};
use serde_json::json;

const EXAMPLE: &str = include_str!("../../../tests/formal/Alternatives.lath");

const OPERATIONS: &str = include_str!("../../../docs/milestones/Operations.lath");

const LOOKUP: &str = include_str!("../../../docs/milestones/Lookup.lath");
const CITATIONS: &str = include_str!("../../../docs/milestones/Citations.lath");

#[test]
fn query_holes_never_emit_proofs_and_citations_keep_their_propositions() {
    reject(LOOKUP, "library.hole");
    reject(
        &CITATIONS.replace("let A : Prop", "let A : Prop(B)"),
        "scope.universe",
    );
    let report = mir::library::compile(CITATIONS).unwrap();
    let out = &report["emission"];
    let back = recover(json!({"module":out["module"], "code":out["code"]}));
    assert_eq!(back["emission"]["code"], out["code"]);
    for part in ["let A : Prop", "let B : Prop", "S ⊆ T", "¬ A", "x ∈ T"] {
        assert!(back["source"].as_str().unwrap().contains(part), "{part}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn queries_require_the_pinned_library_and_only_direct_holes() {
    let query = |source: &str, revision: &str| {
        mir::library::search(&json!({"source":source,"mathlib":revision,"budget":4}).to_string())
    };
    let pin = "c44e0c8ee63ca166450922a373c7409c5d26b00b";
    assert!(query(LOOKUP, "untrusted")
        .unwrap_err()
        .message
        .contains("library.pin"));
    let other = LOOKUP.replace("Mathlib.Logic.Basic", "Other.Module");
    assert!(query(&other, pin)
        .unwrap_err()
        .message
        .contains("library.import"));
    for (old, new, reason) in [
        ("by ?logic", "by deny", "library.query"),
        ("by ?sets", "take a\n  by ?sets", "library.query"),
        (
            "use Set as Sets",
            "use Other.Module as Sets",
            "library.external",
        ),
        (
            "use Set as Sets",
            "use congr_arg_heq as Sets",
            "library.dependentResult",
        ),
        ("show x ∈ T", "show contrapositive", "scope.unknown"),
    ] {
        let rejected = query(&LOOKUP.replace(old, new), pin).unwrap();
        assert_eq!(rejected["diagnostics"][0]["code"], reason);
        assert!(rejected["emission"].is_null());
        assert!(rejected.get("goals").is_none());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn a_stale_reply_cannot_rewrite_another_library_snapshot() {
    let query = json!({"source":LOOKUP,"budget":4,
        "mathlib":"c44e0c8ee63ca166450922a373c7409c5d26b00b"});
    let mut request = json!({"query":query, "revision":"0".repeat(64),"choices":["old"]});
    let reject =
        |input: &serde_json::Value| mir::library::cite(&input.to_string()).unwrap_err().message;
    assert!(reject(&request).contains("library.revision"));
    request["proof"] = json!("by anotherReason");
    assert!(reject(&request).contains("unknown field"));
    request.as_object_mut().unwrap().remove("proof");
    request["query"]["candidates"] = json!([]);
    assert!(reject(&request).contains("unknown field"));
}

const CALCULATIONS: &str = include_str!("../../../docs/milestones/Calculations.lath");

#[test]
fn equality_links_share_endpoints_and_keep_the_law_applications() {
    let report = mir::library::compile(CALCULATIONS).unwrap();
    let mir = &report["mir"];
    assert_eq!(mir["extensions"]["libraryCalculations"], 1);
    let rows = mir["nodes"].as_array().unwrap();
    let links: Vec<_> = rows
        .iter()
        .filter(|n| n["kind"] == "equalityLink")
        .collect();
    assert_eq!(links.len(), 9);
    for (i, law) in [
        "associativity",
        "commutativity",
        "associativity",
        "leftIdentity",
        "",
        "commutativity",
        "associativity",
        "",
        "rightIdentity",
    ]
    .into_iter()
    .enumerate()
    {
        let n = if i < 3 { i + 1 } else { i - 2 };
        let entry = &links[i]["equality"];
        assert_eq!(links[i]["number"], n);
        assert_eq!(links[i]["status"], "pending");
        if n > 1 {
            assert_eq!(entry["left"], links[i - 1]["equality"]["right"]);
        }
        if law.is_empty() {
            assert_eq!(entry["laws"], json!([]));
        } else {
            let used = &entry["laws"][0];
            let row = rows.iter().find(|n| n["id"] == *used).unwrap();
            assert_eq!(row["form"], law);
        }
    }
    let out = &report["emission"];
    let back = recover(json!({"module":out["module"], "code":out["code"]}));
    assert_eq!(back["emission"]["code"], out["code"]);
    assert_eq!(
        back["source"]
            .as_str()
            .unwrap()
            .matches("calculation\n")
            .count(),
        2
    );
}

#[test]
fn calculation_reasons_can_start_on_the_following_line() {
    let inline = "a * (b * c) = a * b * c   by reverse(p.associativity(a, b, c))";
    let code = |s: &str| mir::library::compile(s).unwrap()["emission"]["code"].clone();
    let original = code(CALCULATIONS);
    assert!(original.is_string());
    for (before_eq, before_by) in [("\n", " "), (" ", "\n"), ("\r\n", "\r\n")] {
        let written = format!(
            "a * (b * c){before_eq}      = a * b * c{before_by}        by reverse(p.associativity(a, b, c))"
        );
        let source = CALCULATIONS.replace(inline, &written);
        assert_ne!(source, CALCULATIONS);
        let view = mir::library::compile(&source).unwrap();
        let emitted = &view["emission"];
        assert_eq!(emitted["code"], original);
        let links: Vec<_> = view["mir"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|n| n.get("equality"))
            .collect();
        assert_eq!(links[0]["right"], links[1]["left"]);
        let span = &links[0]["span"];
        assert_eq!(
            source[span[0].as_u64().unwrap() as usize..span[1].as_u64().unwrap() as usize]
                .trim_end(),
            written
        );
        let back = recover(json!({"module":emitted["module"],"code":original}));
        assert_eq!(back["emission"]["code"], original);
        reject(
            &source.replace("by reverse(p.associativity(a, b, c))", "by missing"),
            "scope.unknown",
        );
        reject(
            &source.replace("by reverse(p.associativity(a, b, c))", ""),
            "syntax.invalid",
        );
    }
}

#[test]
fn exchange_requires_commutativity_even_inside_a_map() {
    for kind in ["semigroup", "monoid"] {
        reject(
            &CALCULATIONS.replace(&format!("commutative {kind}"), kind),
            "algebra.commutativity",
        );
    }
    let plain = OPERATIONS
        .split("theorem exchange")
        .next()
        .unwrap()
        .replace("commutative semigroup", "semigroup");
    let report = mir::library::compile(&plain).unwrap();
    let out = &report["emission"];
    let back = recover(json!({"module":out["module"], "code":out["code"]}));
    assert!(back["source"]
        .as_str()
        .unwrap()
        .contains("  semigroup p on A"));
    assert_eq!(back["emission"]["code"], out["code"]);
}

#[test]
fn named_structures_preserve_both_orders_and_inherited_laws() {
    let report = mir::library::compile(OPERATIONS).unwrap();
    let mir = &report["mir"];
    assert_eq!(mir["extensions"]["algebra"], 1);
    let structures: Vec<_> = mir["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|n| n.get("algebra"))
        .collect();
    assert_eq!(structures.len(), 8);
    for (i, structure) in structures.iter().enumerate() {
        let monoid = matches!(i, 2 | 3 | 6 | 7);
        assert_eq!(structure["selected"], !matches!(i, 5 | 6));
        assert_eq!(structure["hasIdentity"], monoid);
        let laws = structure["laws"].as_array().unwrap();
        assert_eq!(laws.len(), if monoid { 4 } else { 2 });
        assert_eq!(laws[0]["name"], "associativity");
        assert_eq!(laws[1]["name"], "commutativity");
        if monoid {
            assert_eq!(structure["extends"], "CommSemigroup");
            assert_eq!(structure["identity"], "one");
            assert_eq!(laws[2]["name"], "leftIdentity");
            assert_eq!(laws[3]["name"], "rightIdentity");
        }
    }
    let out = &report["emission"];
    let back = recover(json!({"module":out["module"],"code":out["code"]}));
    assert_eq!(back["emission"]["code"], out["code"]);
    let text = back["source"].as_str().unwrap();
    for fragment in [
        "use operation p",
        "use operation q",
        "a * b * c = a * (b * c)",
        "p.operation(b, p.identity)",
        "by p.associativity(a, b, c)",
        "by q.leftIdentity(a)",
    ] {
        assert!(text.contains(fragment), "{fragment}");
    }
}

#[test]
fn laws_require_the_right_structure_and_an_unambiguous_operation() {
    for (old, new, code) in [
        ("  use operation p\n", "", "algebra.ambiguous"),
        ("use operation q", "use operation A", "algebra.choice"),
        ("semigroup p on A", "semigroup p on X", "algebra.carrier"),
        ("semigroup q on A", "semigroup p on A", "scope.duplicate"),
        (
            "p.associativity(a, b, c)",
            "p.associativity(a, b)",
            "algebra.arity",
        ),
        (
            "p.commutativity(a, b)",
            "p.leftIdentity(a)",
            "algebra.identity",
        ),
        (
            "p.commutativity(a, b)",
            "a.commutativity(a, b)",
            "algebra.structure",
        ),
        ("a * b * c", "a * b / c", "algebra.grouping"),
        ("a * b * c", "1 * b * c", "algebra.identity"),
        (
            "p.commutativity(a, b)",
            "z.commutativity(a, b)",
            "scope.unknown",
        ),
    ] {
        reject(&OPERATIONS.replacen(old, new, 1), code);
    }
    let result = mir::library::compile(OPERATIONS).unwrap();
    let out = &result["emission"];
    let code = out["code"].as_str().unwrap();
    for changed in [
        code.replace(
            "[«p» : _root_.CommSemigroup «A»]",
            "(«p» : _root_.CommSemigroup «A»)",
        ),
        code.replace(
            "(«q» : _root_.CommSemigroup «A»)",
            "[«q» : _root_.CommSemigroup «A»]",
        ),
        code.replace("«p».mul_comm", "«p».mul_one"),
        code.replace("«q».mul «q».one", "«p».mul «q».one"),
        code.replace("«q».mul «q».one", "«q».mul «p».one"),
    ] {
        assert_ne!(changed, code);
        let input = json!({"module":out["module"],"code":changed});
        let result = mir::library::recover(&input.to_string()).unwrap();
        assert_eq!(result["state"], "rejected");
        assert!(result["emission"].is_null());
    }
}

const INTERSECTIONS: &str = include_str!("../../../docs/milestones/Intersections.lath");

#[test]
fn membership_has_two_separate_directions_and_one_arbitrary_element() {
    let result = mir::library::compile(INTERSECTIONS).unwrap();
    let mir = &result["mir"];
    assert_eq!(mir["extensions"]["setMembership"], 1);
    let branches: Vec<_> = mir["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|n| n.get("inclusion").is_some())
        .collect();
    assert_eq!(branches.len(), 2);
    let (a, b) = (branches[0], branches[1]);
    assert_eq!(a["direction"], "forward");
    assert_eq!(b["direction"], "backward");
    assert_eq!(a["element"], b["element"]);
    assert_ne!(a["premise"], b["premise"]);
    assert_eq!(a["inclusion"]["from"], b["inclusion"]["to"]);
    assert_eq!(b["inclusion"]["from"], a["inclusion"]["to"]);
    assert_ne!(a["inclusion"]["from"], b["inclusion"]["from"]);
    let out = &result["emission"];
    let back = recover(json!({"module":out["module"], "code":out["code"]}));
    let source = back["source"].as_str().unwrap();
    assert!(source.contains("by membership x\n  forward h"));
    assert!(source.contains("\n  backward k"));
    assert!(source.contains("U ∩ V"));
    assert_eq!(back["emission"]["code"], out["code"]);
    // The same spelling can be used twice. Each branch owns its own proof.
    let reused = INTERSECTIONS
        .replace("backward k", "backward h")
        .replace("(k)", "(h)");
    let a = mir::library::compile(&reused).unwrap();
    let branches: Vec<_> = a["mir"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|n| n.get("premise"))
        .collect();
    assert_eq!(branches.len(), 2);
    assert_ne!(branches[0], branches[1]);
}

#[test]
fn one_direction_and_a_proof_from_the_other_direction_are_insufficient() {
    reject(
        &INTERSECTIONS.replace(
            "  backward k\n    by construction firstOf(k), secondOf(k)\n",
            "",
        ),
        "syntax.invalid",
    );
    reject(
        &INTERSECTIONS.replace("firstOf(k)", "firstOf(h)"),
        "scope.unknown",
    );
    reject(
        &INTERSECTIONS.replace("by membership x", "by membership U"),
        "scope.duplicate",
    );
    reject(
        &INTERSECTIONS.replace("forward h", "forward x"),
        "scope.duplicate",
    );
    let compiled = mir::library::compile(INTERSECTIONS).unwrap();
    let out = &compiled["emission"];
    let code = out["code"].as_str().unwrap();
    for changed in [
        code.replace("apply Iff.intro", "apply And.intro"),
        code.replace("· intro «k»", "·"),
        code.replace("apply Set.ext", "apply Eq.refl"),
    ] {
        assert_ne!(code, changed);
        let req = json!({"module":out["module"], "code":changed});
        let refused = mir::library::recover(&req.to_string()).unwrap();
        assert_eq!(refused["state"], "rejected");
        assert!(refused["emission"].is_null());
    }
}

const SET_MAPS: &str = include_str!("../../../docs/milestones/SetMaps.lath");

#[test]
fn set_bounds_recover_their_binder_membership_and_connective() {
    let result = mir::library::compile(SET_MAPS).unwrap();
    let mir = &result["mir"];
    assert_eq!(mir["extensions"]["boundedQuantifiers"], 1);
    let bounds = mir["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|n| n.get("bounded"))
        .collect::<Vec<_>>();
    assert_eq!(bounds.len(), 5);
    for bound in bounds {
        let op = if bound["quantifier"] == "∀" {
            "→"
        } else {
            "∧"
        };
        assert_eq!(bound["connective"], op);
        assert_ne!(bound["set"], bound["predicate"]);
    }
    let out = &result["emission"];
    let back = recover(json!({"module":out["module"],"code":out["code"]}));
    let source = back["source"].as_str().unwrap();
    assert!(source.contains("∃ x ∈ S, f(x) = y"));
    assert!(source.contains("∀ x ∈ S, x ∈ preimage(f, T)"));
    assert!(source.contains("by construction x, hx, "));
    // Recovered aliases have different byte lengths. Check the new source
    // map against its own bytes and preserve the entire generated program.
    assert_eq!(
        back["emission"],
        mir::library::compile(source).unwrap()["emission"]
    );
    for field in ["code", "names", "imports", "module"] {
        assert_eq!(back["emission"][field], out[field]);
    }
    let code = out["code"].as_str().unwrap();
    for (old, bad) in [
        ("(«x» ∈ «S») ∧", "(«x» ∈ «S») →"),
        ("(«x» ∈ «S») →", "(«x» ∈ «S») ∧"),
        ("(«x» ∈ «S») ∧", "(«y» ∈ «S») ∧"),
    ] {
        let changed = code.replace(old, bad);
        assert_ne!(changed, code);
        let request = json!({"module":out["module"],"code":changed});
        let rejected = mir::library::recover(&request.to_string()).unwrap();
        assert_eq!(rejected["state"], "rejected");
        assert!(rejected["emission"].is_null());
    }
}

#[test]
fn set_expression_is_outside_the_element_scope() {
    for (old, new, error) in [
        ("∃ x ∈ S", "∃ x ∈ x", "scope.unknown"),
        ("∀ x ∈ S", "∀ S ∈ S", "scope.duplicate"),
        ("∃ x ∈ S", "∃ y ∈ S", "scope.duplicate"),
        ("by h\nend", "by x\nend", "scope.unknown"),
    ] {
        reject(&SET_MAPS.replace(old, new), error);
    }
}

const SQUARES: &str = include_str!("../../../docs/milestones/Squares.lath");

#[test]
fn squares_equivalences_and_unused_arguments_have_distinct_origins() {
    let result = mir::library::compile(SQUARES).unwrap();
    let graph = &result["mir"];
    for marker in ["librarySquares", "libraryEquivalence", "anonymousFunctions"] {
        assert_eq!(graph["extensions"][marker], 1);
    }
    let nodes = graph["nodes"].as_array().unwrap();
    let squares: Vec<_> = nodes.iter().filter(|n| n["form"] == "square").collect();
    assert_eq!(squares.len(), 6);
    for square in squares {
        assert_ne!(square["base"], square["origin"]);
        assert!(square["base"].is_string());
        assert_eq!(square["exponent"], 2);
        assert_eq!(square["status"], "pending");
    }
    let pairs: Vec<_> = nodes.iter().filter_map(|n| n.get("equivalence")).collect();
    assert_eq!(pairs.len(), 2);
    for pair in pairs {
        assert_ne!(pair["left"], pair["right"]);
        assert!(pair["operator"].is_string());
    }
    assert_eq!(
        nodes
            .iter()
            .filter(|n| n["form"] == "function" && n["anonymous"] == true)
            .count(),
        4
    );
    assert_eq!(
        nodes.iter().filter(|n| n["form"] == "finiteAccess").count(),
        3
    );
    let out = &result["emission"];
    let code = out["code"].as_str().unwrap();
    let back = recover(json!({"module":out["module"],"code":code}));
    assert_eq!(back["emission"]["code"], code);
    for part in ["x[0] ^ 2", "_ ↦", "↔ ∃", "↔ ∀"] {
        assert!(back["source"].as_str().unwrap().contains(part), "{part}");
    }
    for (from, to) in [("^ 2", "^ 3"), ("↔", "⇔"), ("fun _ =>", "fun ? =>")] {
        let changed = code.replacen(from, to, 1);
        assert_ne!(changed, code);
        let bad = recover(json!({"module":out["module"],"code":changed}));
        assert_eq!(bad["state"], "rejected");
        assert!(bad["emission"].is_null());
    }
}

#[test]
fn a_square_binds_one_operand_and_an_anonymous_argument_binds_no_name() {
    for (before, after, error) in [
        ("^ 2", "^ 3", "square.exponent"),
        ("^ 2", "^ 2 ^ 2", "square.grouping"),
        ("x(j) ^ 2", "x(j) ^ 2 ^ 2", "square.grouping"),
        ("x[0]", "x[1]", "index.outOfRange"),
        ("_ ↦ reflexive(0)", "_ ↦ reflexive(_)", "syntax.invalid"),
        ("_ ↦ reflexive(0)", "_ ↦ hidden", "scope.unknown"),
    ] {
        reject(&SQUARES.replacen(before, after, 1), error);
    }
    reject(
        &OPERATIONS.replacen("a * b * c", "a * b ^ 2 * c", 1),
        "algebra.grouping",
    );
    for term in [
        "(∑ i < n, x(i) ^ 2) ^ 2",
        "∑ i < n, x(i) * x(i) ^ 2",
        "∑ i < n, (x(i) * x(i)) ^ 2",
    ] {
        let example = SQUARES.replacen("∑ i < n, x(i) ^ 2", term, 1);
        let result = mir::library::compile(&example).unwrap();
        let out = &result["emission"];
        assert!(out["code"].is_string(), "{term}");
        let back = recover(json!({"module":out["module"],"code":out["code"]}));
        assert_eq!(back["emission"]["code"], out["code"], "{term}");
        assert!(back["source"].as_str().unwrap().contains(term), "{term}");
    }
}

const SUM_LAWS: &str = include_str!("../../../docs/milestones/SumLaws.lath");

#[test]
fn natural_induction_keeps_the_previous_case_local_to_the_successor() {
    let result = mir::library::compile(SUM_LAWS).unwrap();
    assert_eq!(result["mir"]["extensions"]["libraryInduction"], 1);
    let nodes = result["mir"]["nodes"].as_array().unwrap();
    let item = nodes
        .iter()
        .find(|n| n["form"] == "libraryInduction")
        .unwrap();
    let step = &item["induction"];
    assert_eq!(step["principle"], "Nat.rec");
    let get = |key: &str| nodes.iter().find(|n| n["id"] == step[key]).unwrap();
    assert_eq!(get("input")["name"], "n");
    assert_eq!(get("predecessor")["name"], "k");
    assert_eq!(get("hypothesis")["name"], "prior");
    assert_eq!(get("zero")["case"], "zero");
    assert_eq!(get("successor")["case"], "successor");
    assert_eq!(result["verified"], false);
    let out = &result["emission"];
    let short = SUM_LAWS.replace("case successor", "case succ");
    assert_eq!(
        mir::library::compile(&short).unwrap()["emission"]["code"],
        out["code"]
    );
    let back = recover(json!({"module":out["module"],"code":out["code"]}));
    assert_eq!(back["emission"]["code"], out["code"]);
    let manuscript = back["source"].as_str().unwrap();
    assert!(manuscript.contains("induction n\n  case zero"));
    assert!(manuscript.contains("case successor k prior"));
    let code = out["code"].as_str().unwrap();
    for (from, to) in [
        ("_root_.Nat.rec", "_root_.Nat.strongRecOn"),
        ("case zero =>", "case succ =>"),
        ("case succ «k» «prior» =>", "case succ «k» =>"),
    ] {
        let changed = code.replacen(from, to, 1);
        assert_ne!(changed, code);
        let bad = recover(json!({"module":out["module"],"code":changed}));
        assert_eq!(bad["state"], "rejected");
        assert!(bad["emission"].is_null());
    }
}

#[test]
fn induction_cannot_reuse_the_old_input_or_capture_another_name() {
    for (old, new, error) in [
        ("induction n", "induction missing", "scope.unknown"),
        ("induction n", "induction nextSquare", "proof.induction"),
        (
            "case successor k prior",
            "case successor k k",
            "scope.duplicate",
        ),
        (
            "case successor k prior",
            "case successor k n",
            "scope.duplicate",
        ),
        (
            "case successor k prior",
            "case successor last prior",
            "scope.duplicate",
        ),
        (
            "by sumEmpty(i ↦ 2 * position(i) + 1)",
            "by prior",
            "scope.unknown",
        ),
        ("by nextSquare(k)", "by nextSquare(n)", "scope.unknown"),
        ("by sumOdds(0)", "by prior", "scope.unknown"),
    ] {
        let bad = SUM_LAWS.replacen(old, new, 1);
        assert_ne!(bad, SUM_LAWS);
        reject(&bad, error);
    }
}

const FINITE_ROWS: &str = include_str!("../../../docs/milestones/FiniteRows.lath");

#[test]
fn sums_retain_their_bound_and_fresh_position_through_readback() {
    let result = mir::library::compile(FINITE_ROWS).unwrap();
    assert_eq!(result["verified"], false);
    let graph = &result["mir"];
    assert_eq!(graph["extensions"]["finiteFamilies"], 1);
    let nodes = graph["nodes"].as_array().unwrap();
    let sums: Vec<_> = nodes.iter().filter(|n| n["form"] == "finiteSum").collect();
    assert_eq!(sums.len(), 4);
    for sum in sums {
        let data = &sum["finite"];
        assert_eq!(data["lower"], 0);
        assert_ne!(data["upper"], data["body"]);
        let index = nodes.iter().find(|b| b["id"] == data["index"]).unwrap();
        assert_eq!(index["role"], "index");
        assert_eq!(index["name"], "i");
    }
    let entries: Vec<_> = nodes
        .iter()
        .filter(|n| n["form"] == "finiteAccess")
        .collect();
    assert_eq!(entries.len(), 5);
    for access in &entries {
        let data = &access["finite"];
        let family = nodes.iter().find(|d| d["id"] == data["family"]).unwrap();
        for field in ["element", "upper"] {
            assert!(data[field].is_string());
            assert_eq!(data[field], family["finite"][field]);
        }
    }
    assert!(entries[0]["finite"]["proof"].is_string());
    assert!(entries[1]["finite"]["proof"].is_null());
    let out = &result["emission"];
    let back = recover(json!({"module":out["module"],"code":out["code"]}));
    let source = back["source"].as_str().unwrap();
    for notation in ["∑ i < n, x(i) * y(i)", "f[k, hk]", "xs[0] = xs[2]"] {
        assert!(source.contains(notation));
    }
    assert_eq!(back["emission"]["code"], out["code"]);
    let code = out["code"].as_str().unwrap();
    let guard = "attribute [-instance] _root_.Fin.instNatCast\n";
    let numerals = "attribute [-instance] _root_.Fin.instOfNat\n";
    assert_eq!(code.matches(guard).count(), 1);
    assert_eq!(code.matches(numerals).count(), 1);
    for (from, to) in [
        (guard, ""),
        (numerals, ""),
        (numerals, guard),
        ("[-instance]", "[instance]"),
        ("_root_.Fin.instNatCast", "_root_.Nat.instNatCast"),
        ("_root_.Finset.univ", "_root_.Finset.range"),
        ("_root_.Fin.mk 2", "_root_.Fin.mk 3"),
        ("_root_.of_decide_eq_true rfl", "by decide"),
        ("noncomputable def", "def"),
    ] {
        let changed = code.replacen(from, to, 1);
        assert_ne!(changed, code);
        let bad = recover(json!({"module":out["module"], "code":changed}));
        assert_eq!(bad["state"], "rejected");
        assert!(bad["emission"].is_null());
    }
}

#[test]
fn nested_sums_and_quantified_families_keep_separate_scopes() {
    let source = "module Sample
import Mathlib.Algebra.BigOperators.Fin
namespace Sample
use Eq.refl as reflexive
theorem grid
  show ∀ x : Fin(2) → ℕ, (∑ i < 2, ∑ j < 2, x(i) * x(j)) = (∑ k < 2, ∑ m < 2, x(k) * x(m))
proof
  take x
  by reflexive(∑ i < 2, ∑ j < 2, x(i) * x(j))
end
";
    let result = mir::library::compile(source).unwrap();
    assert_eq!(result["state"], "pending", "{}", result["diagnostics"]);
    let out = &result["emission"];
    let back = recover(json!({"module":out["module"],"code":out["code"]}));
    assert_eq!(back["emission"]["code"], out["code"]);
    reject(&source.replacen("x(i)", "x[2]", 1), "index.outOfRange");
    reject(&source.replacen("x(i)", "x(2)", 1), "index.proof");
}

#[test]
fn real_outputs_can_use_imported_operations_without_a_local_sum() {
    let source = "module Later.Functions
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
namespace Later

use Prior.minus as minus

define scalar
  let a : ℝ
  type ℝ
  value a * a
end

define subtract
  let n : ℕ
  let x : Fin(n) → ℝ
  let y : Fin(n) → ℝ
  type Fin(n) → ℝ
  value minus(n, x, y)
end

define table
  type ℕ → (ℕ → ℝ)
  value _ ↦ _ ↦ 0
end

define count
  type ℝ → ℕ
  value _ ↦ 0
end

define positive
  let a : ℝ
  type Prop
  value 0 < a
end
";
    let result = mir::library::compile(source).unwrap();
    let out = &result["emission"];
    let code = out["code"].as_str().unwrap();
    for name in ["scalar", "subtract", "table"] {
        assert!(code.contains(&format!("\nnoncomputable def «{name}»")));
    }
    for name in ["count", "positive"] {
        assert!(code.contains(&format!("\ndef «{name}»")));
    }
    let back = recover(json!({"module":out["module"],"code":code}));
    assert_eq!(back["emission"]["code"], code);
    for changed in [
        code.replacen("noncomputable def", "def", 1),
        code.replace("def «count»", "noncomputable def «count»"),
    ] {
        let bad = recover(json!({"module":out["module"], "code":changed}));
        assert_eq!(bad["state"], "rejected");
    }
}

#[test]
fn each_axis_keeps_its_bound_through_application_and_transpose() {
    let source = "module Axes.Table
import Mathlib.Algebra.BigOperators.Fin
namespace Axes

define row
  let m : ℕ
  let n : ℕ
  let A : Fin(m) → Fin(n) → ℕ
  let i : Fin(m)
  type Fin(n) → ℕ
  value A(i)
end

define transpose
  let m : ℕ
  let n : ℕ
  let A : Fin(m) → Fin(n) → ℕ
  type Fin(n) → Fin(m) → ℕ
  value j ↦ i ↦ A(i, j)
end

define total
  let n : ℕ
  let u : Fin(n) → ℕ
  type ℕ
  value ∑ k < n, u(k)
end

define sample
  let A : Fin(2) → Fin(3) → ℕ
  let i : Fin(2)
  let j : Fin(3)
  type ℕ
  value row(2, 3, A, i, j)
end
";
    let sample = "row(2, 3, A, i, j)";
    for good in [
        sample,
        "A(i, j)",
        "total(3, A(i))",
        "total(3, row(2, 3, A, i))",
        "row(3, 2, transpose(2, 3, A), j, i)",
    ] {
        let doc = source.replace(sample, good);
        let result = mir::library::compile(&doc).unwrap();
        let out = &result["emission"];
        assert!(out["code"].is_string(), "{good}: {}", result["diagnostics"]);
        let back = recover(json!({"module":out["module"],"code":out["code"]}));
        assert_eq!(back["emission"]["code"], out["code"], "{good}");
    }
    for bad in [
        "A(2, j)",
        "A(i, 3)",
        "A(i, (3 : Fin(3)))",
        "A(i, 1 + 2)",
        "row(2, 3, A, 2, j)",
        "row(2, 3, A, i, 3)",
        "transpose(2, 3, A, j, 2)",
    ] {
        reject(&source.replace(sample, bad), "index.proof");
    }
    for bad in [
        "A(j, i)",
        "A(i, i)",
        "row(2, 3, A, i, i)",
        "transpose(2, 3, A, j, j)",
    ] {
        reject(&source.replace(sample, bad), "index.dimension");
    }
    for bad in ["total(2, A(i))", "total(2, row(2, 3, A, i))"] {
        reject(&source.replace(sample, bad), "family.dimension");
    }
    for (call, axis, expected, actual) in [
        ("row(4, 3, A, i, j)", 1, "4", "2"),
        ("row(2, 4, A, i, j)", 2, "4", "3"),
        ("row(3, 4, transpose(2, 3, A), j, i)", 2, "4", "2"),
    ] {
        let doc = source.replace(sample, call);
        let bad = mir::library::compile(&doc).unwrap();
        let issue = &bad["diagnostics"][0];
        assert_eq!(issue["code"], "family.dimension", "{call}: {issue}");
        assert_eq!(issue["dimensionAxis"], axis);
        assert_eq!(issue["expectedDimension"], expected);
        assert_eq!(issue["actualDimension"], actual);
        assert!(bad["emission"].is_null());
    }
}

#[test]
fn dimensions_follow_local_definitions_and_their_applied_arguments() {
    let source = include_str!("../../../tests/formal/MixedDimensions.lath");
    let at = source.rfind("y)").unwrap();
    let bad = mir::library::compile(source).unwrap();
    assert_eq!(
        bad["diagnostics"],
        json!([{"code":"family.dimension","span":[at,at+1],
            "expectedDimension":"2","actualDimension":"3",
            "message":"Expected a family on Fin(2), found one on Fin(3)."}])
    );
    assert!(bad["emission"].is_null());
    let renamed = source.replace("dot", "product");
    reject(&renamed, "family.dimension");
    reject(
        &source.replace("dot(2, x, y)", "dot(2, (y), x)"),
        "family.dimension",
    );
    reject(
        &source.replace("dot(2, x, y)", "dot(3, x, y)"),
        "family.dimension",
    );
    let nested = source
        .replace(
            "define pairing",
            "define copy
  let n : ℕ
  let z : Fin(n) → ℝ
  type Fin(n) → ℝ
  value z
end

define pairing",
        )
        .replace("dot(2, x, y)", "dot(2, x, copy(3, y))");
    reject(&nested, "family.dimension");
    let literal = source
        .replace(
            "define pairing",
            "define three
  type Fin(3) → ℝ
  value _ ↦ 0
end

define pairing",
        )
        .replace("dot(2, x, y)", "dot(2, x, three)");
    reject(&literal, "family.dimension");
    for valid in [
        source.replace("Fin(3)", "Fin(2)"),
        source.replace("dot(2, x, y)", "dot(2, x, x)"),
        source.replace("dot(2, x, y)", "dot(3, y, y)"),
        nested.replace("copy(3, y)", "copy(2, x)"),
    ] {
        let report = mir::library::compile(&valid).unwrap();
        assert_eq!(report["state"], "pending", "{report}");
        let out = &report["emission"];
        let back = recover(json!({"module":out["module"],"code":out["code"]}));
        assert_eq!(out["code"], back["emission"]["code"]);
    }
}

#[test]
fn direct_family_arguments_cannot_change_the_bound_or_reduce_a_natural_modulo_it() {
    let source = "module Example.Indices
import Mathlib.Algebra.BigOperators.Fin
namespace Example

define total
  let y : Fin(1) → ℕ
  type ℕ
  value ∑ i < 2, y(i)
end
";
    let core_only = source
        .replace("Mathlib.Algebra.BigOperators.Fin", "Init")
        .replace("∑ i < 2, y(i)", "y[0]");
    let core = mir::library::compile(&core_only).unwrap();
    assert!(core["emission"]["code"]
        .as_str()
        .unwrap()
        .contains("attribute [-instance] _root_.Fin.instOfNat"));
    assert!(!core["emission"]["code"]
        .as_str()
        .unwrap()
        .contains("instNatCast"));
    let report = mir::library::compile(source).unwrap();
    let start = source.find("y(i)").unwrap() + 2;
    assert_eq!(
        report["diagnostics"],
        json!([{"code":"index.dimension","span":[start, start + 1],
                "expectedDimension":"1","actualDimension":"2",
                "message":"Expected an index in Fin(1), found Fin(2)."}])
    );
    assert!(report["emission"].is_null());
    let direct = source
        .replace("  type", "  let i : Fin(2)\n  type")
        .replace("∑ i < 2, ", "");
    reject(&direct, "index.dimension");
    reject(&direct.replace("Fin(2)", "ℕ"), "index.proof");
    reject(
        &direct
            .replace("Fin(2)", "ℕ")
            .replace("y(i)", "y((i : Fin(1)))"),
        "index.proof",
    );
    reject(
        &direct.replace("y(i)", "y((i : Fin(1)))"),
        "index.dimension",
    );
    let variable = source
        .replace("  let y : Fin(1)", "  let n : ℕ\n  let y : Fin(n + 1)")
        .replace("i < 2", "i < n");
    reject(&variable, "index.dimension");
    for valid in [
        direct.replace("Fin(2)", "Fin((1))"),
        variable.replace("i < n", "i < n + 1"),
        source.replace("i < 2", "i < 1"),
    ] {
        let report = mir::library::compile(&valid).unwrap();
        assert_eq!(report["state"], "pending", "{report}");
        let out = &report["emission"];
        let back = recover(json!({"module":out["module"],"code":out["code"]}));
        assert_eq!(out["code"], back["emission"]["code"]);
    }
}

#[test]
fn finite_indices_reject_capture_missing_bounds_and_modular_numerals() {
    for (from, to, error) in [
        ("∑ i < n", "∑ i < i", "scope.unknown"),
        ("∑ i < n", "∑ x < n", "scope.duplicate"),
        ("∑ i < n", "∑ n < n", "scope.duplicate"),
        ("∑ i < n", "∑ i < n, ∑ i < n", "scope.duplicate"),
        ("= x[0]", "= x(i)", "scope.unknown"),
        ("f[k, hk]", "f[0]", "index.proof"),
        ("f[k, hk]", "f[k, h]", "scope.unknown"),
        ("f[k, hk]", "k[0]", "index.family"),
        ("Fin(n)", "Fin(n, n)", "index.bound"),
        ("x[0]", "x[1]", "index.outOfRange"),
        ("xs[2]", "xs[3]", "index.outOfRange"),
        ("xs[2]", "xs[33, hx]", "index.outOfRange"),
        ("xs[2]", "xs[100000000000000000000000]", "index.outOfRange"),
        ("xs[2]", "xs(3)", "index.proof"),
        ("xs[2]", "xs((3 : Fin(3)))", "index.proof"),
        ("xs[2]", "xs((1 + 2))", "index.proof"),
        ("xs[2]", "xs(2 * 3)", "index.proof"),
        ("(∑ i < 0, x(i)) = 0", "x[0] = 0", "index.outOfRange"),
    ] {
        let bad = FINITE_ROWS.replacen(from, to, 1);
        assert_ne!(bad, FINITE_ROWS);
        reject(&bad, error);
    }
}

const POINTWISE: &str = include_str!("../../../docs/milestones/Pointwise.lath");

#[test]
fn pointwise_proof_binds_the_arbitrary_input_until_the_end_of_the_proof() {
    let result = mir::library::compile(POINTWISE).unwrap();
    assert_eq!(result["diagnostics"], json!([]));
    let mir = &result["mir"];
    assert_eq!(mir["extensions"]["pointwise"], 1);
    let entries = mir["pointwise"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    let entry = &entries[0];
    assert_eq!(entry["input"], "x");
    assert_eq!(entry["principle"], "funext");
    let scope = &entry["scope"];
    let start = scope[0].as_u64().unwrap() as usize;
    let end = scope[1].as_u64().unwrap() as usize;
    assert_eq!(&POINTWISE[start..end], "  by reflexive(f(x))\n");
    let out = &result["emission"];
    assert!(out["code"].as_str().unwrap().contains("  funext «x»\n"));
    let back = recover(json!({"module":out["module"], "code":out["code"]}));
    assert_eq!(back["emission"]["code"], out["code"]);
    assert!(back["source"].as_str().unwrap().contains("pointwise x\n"));
    reject(
        &POINTWISE.replace("pointwise x", "pointwise f"),
        "scope.duplicate",
    );
    reject(
        &POINTWISE.replace("pointwise x", "pointwise y"),
        "scope.unknown",
    );
    reject(
        &POINTWISE.replace("by composeIdentity(negate)", "by reflexive(x)"),
        "scope.unknown",
    );
}

#[test]
fn nested_pointwise_inputs_have_separate_scopes() {
    let source = "module Example
import Init.Data.Function
namespace Example
use Eq.refl as reflexive
theorem identical
  implicit A : Type
  let f : A → A → A
  show f = f
proof
  pointwise x
  pointwise y
  by reflexive(f(x, y))
end
";
    let result = mir::library::compile(source).unwrap();
    let trace = &result["mir"]["pointwise"];
    assert_eq!(trace[0]["input"], "x");
    assert_eq!(trace[1]["input"], "y");
    assert_ne!(trace[0]["binder"], trace[1]["binder"]);
    assert!(trace[0]["scope"][0].as_u64().unwrap() < trace[1]["scope"][0].as_u64().unwrap());
    assert_eq!(trace[0]["scope"][1], trace[1]["scope"][1]);
    reject(
        &source.replace("pointwise y", "pointwise x"),
        "scope.duplicate",
    );
}

const COMPOSITION: &str = include_str!("../../../docs/milestones/Composition.lath");

#[test]
fn compose_with_three_universes_round_trips_as_a_definition() {
    let result = mir::library::compile(COMPOSITION).unwrap();
    assert_eq!(result["diagnostics"], json!([]));
    assert_eq!(result["mir"]["extensions"]["libraryDefinitions"], 1);
    let output = &result["emission"];
    let code = output["code"].as_str().unwrap();
    assert!(code.contains("def «compose» {«A» : (Type «u»)} {«B» : (Type «v»)} {«C» : (Type «w»)}"));
    assert!(code
        .contains("(«f» : («A» → «B»)) («g» : («B» → «C»)) («x» : «A») : «C» := («g» («f» «x»))"));
    let recovered = recover(json!({"module":output["module"],"code":code}));
    assert_eq!(
        recovered["state"], "pending",
        "{}",
        recovered["diagnostics"]
    );
    assert_eq!(recovered["emission"]["code"], code);
    assert!(recovered["source"]
        .as_str()
        .unwrap()
        .contains("value g(f(x))"));
    let bad = recover(json!({"module":output["module"],"code":code.replace("def «", "axiom «")}));
    assert_eq!(bad["state"], "rejected");
}

#[test]
fn domain_mismatches_have_precise_spans_and_capture_is_rejected() {
    for (old, new, at) in [
        ("g : B → C", "g : A → C", "f(x)"),
        ("f : A → B", "f : B → B", "x"),
        ("type C", "type A", "g(f(x))"),
        ("g(f(x))", "g(f(x), x)", "g(f(x), x)"),
        ("g(f(x))", "g(g(f(x)))", "g(f(x))"),
    ] {
        let changed = COMPOSITION.replace(old, new);
        reject(&changed, "type.mismatch");
        let report = mir::library::compile(&changed).unwrap();
        let span = &report["diagnostics"][0]["span"];
        let lo = span[0].as_u64().unwrap() as usize;
        let hi = span[1].as_u64().unwrap() as usize;
        assert_eq!(&changed[lo..hi], at);
    }
    reject(
        &COMPOSITION.replace("g(f(x))", "x ↦ g(f(x))"),
        "scope.duplicate",
    );
    reject(
        &COMPOSITION.replace("let x : A", "let f : A"),
        "scope.duplicate",
    );
    reject(
        &COMPOSITION.replace("Type(v)", "Type(missing)"),
        "scope.universe",
    );
    reject(
        &COMPOSITION.replace("g(f(x))", "compose(f, g, x)"),
        "scope.unknown",
    );
}

#[test]
fn ordered_application_accepts_higher_order_arguments() {
    let pair = COMPOSITION
        .replace(
            "  let x : A",
            "  let applyBoth : (A → B) → (B → C) → A → C\n  let x : A",
        )
        .replace("g(f(x))", "applyBoth(f, g, x)");
    let result = mir::library::compile(&pair).unwrap();
    assert_eq!(result["diagnostics"], json!([]));
    reject(&pair.replace("f, g, x", "g, f, x"), "type.mismatch");
}

#[test]
fn unqualified_targets_preserve_the_interval_and_strict_epsilon_condition() {
    let source = include_str!("../../../docs/milestones/zeta23/Solution.lath");
    let report = mir::library::compile(source).unwrap();
    assert_eq!(report["state"], "pending", "{}", report["diagnostics"]);
    let emission = &report["emission"];
    assert_eq!(emission["names"], json!(["two_thirds_on_critical_line"]));
    let code = emission["code"].as_str().unwrap();
    assert!(code.contains("\nsection\ntheorem «two_thirds_on_critical_line»"));
    assert!(code.contains("«epsilon» > 0"));
    assert!(code.contains("«T» ≥ «threshold»"));
    for count in ["Ncount", "N0star"] {
        assert!(code.contains(&format!("_root_.«{count}» «T» (2 * «T»)")));
    }
    assert!(code.contains("exact (_root_.«Zeta23».«thmA₁» _root_.«Zeta23».«zetaEF»)"));
    let back = recover(json!({"module":"Solution","code":code}));
    assert_eq!(back["emission"]["code"], code);
    assert!(back["source"].as_str().unwrap().contains("namespace _\n"));
    reject(
        &source.replace("namespace _", "namespace _.Nested"),
        "syntax.invalid",
    );
    reject(
        &source.replace("Zeta23.zetaEF", "two_thirds_on_critical_line"),
        "module.reference",
    );
}

#[test]
fn root_aliases_do_not_create_a_hidden_namespace() {
    let source = r#"module Names
import Basic
namespace _
theorem identity as "ℚ_ident"
  let x : ℚ
  assume hx : x ≠ 0
  show x ≠ 0
proof
  by hx
end
theorem again
  let x : ℚ
  assume hx : x ≠ 0
  show x ≠ 0
proof
  by identity(x, hx)
end
"#;
    let report = mir::library::compile(source).unwrap();
    let emission = &report["emission"];
    assert_eq!(emission["names"], json!(["ℚ_ident", "again"]));
    let code = emission["code"].as_str().unwrap();
    assert!(code.contains("exact (_root_.«ℚ_ident» «x» «hx»)"));
    let back = recover(json!({"module":"Names","code":code, "aliases":{"ℚ_ident":"identity"}}));
    assert_eq!(back["emission"]["code"], code);
    reject(
        &source.replace("theorem again", "theorem again as \"ℚ_ident\""),
        "scope.duplicate",
    );
}

#[test]
fn inline_functions_bind_only_their_own_bodies() {
    let source = "module Example
import Basic
namespace Example
theorem keep
  show ∃ n : ℕ, ∀ x : ℕ, x = n → x = n
proof
  by construction 0, x ↦ h ↦
    (h : x = 0)
end
";
    let compiled = mir::library::compile(source).unwrap();
    let out = &compiled["emission"];
    let code = out["code"].as_str().unwrap();
    assert!(code.contains("⟨0, (fun «x» => (fun «h» => («h» : («x» = 0))))⟩"));
    let restored = recover(json!({"module":"Example","code":code}));
    assert!(restored["source"]
        .as_str()
        .unwrap()
        .contains("x ↦ h ↦ (h : x = 0)"));
    reject(&source.replace("0, x ↦", "x, x ↦"), "scope.unknown");
    reject(&source.replace("h ↦", "x ↦"), "scope.duplicate");
    reject(&source.replace("h ↦", "second ↦"), "scope.unknown");
    reject(&source.replace("x ↦", "fun x =>"), "syntax.invalid");
}

#[test]
fn anonymous_quantifiers_retain_the_domain_and_require_a_witness() {
    let source = "module Examples.Pairs
import Basic
namespace Examples
use Eq.refl as reflexivity
theorem inhabited
  show ∃ _ : ℕ, 0 = 0
proof
  by construction 0, reflexivity(0)
end
";
    let report = mir::library::compile(source).unwrap();
    let out = &report["emission"];
    assert!(out["code"].as_str().unwrap().contains("(∃ _ : ℕ, (0 = 0))"));
    let back = recover(json!({"module":out["module"],"code":out["code"]}));
    assert!(back["source"].as_str().unwrap().contains("∃ _ : ℕ, 0 = 0"));
    reject(
        &source.replace("construction 0,", "construction _,"),
        "syntax.invalid",
    );
    reject(&source.replace("0 = 0", "missing = 0"), "scope.unknown");
    let universal = source
        .replace("∃ _", "∀ _")
        .replace("by construction 0, ", "take x\n  by ");
    let all = mir::library::compile(&universal).unwrap();
    assert!(all["emission"]["code"]
        .as_str()
        .unwrap()
        .contains("(∀ _ : ℕ, (0 = 0))"));
}

#[test]
fn published_names_keep_one_local_binding_and_a_unique_owner() {
    let source = r#"module Examples.Basis
import Basic
namespace Examples
use True as P
use True.intro as fact
theorem base as "ℓ2_case"
  show P
proof
  by fact
end
theorem next as "theorem"
  show P
proof
  by base
end
"#;
    let result = mir::library::compile(source).unwrap();
    let out = &result["emission"];
    assert_eq!(
        out["names"],
        json!(["Examples.ℓ2_case", "Examples.theorem"])
    );
    let code = out["code"].as_str().unwrap();
    assert!(code.contains("exact _root_.«Examples».«ℓ2_case»"));
    let mut request = json!({"module":out["module"],"code":code});
    assert_eq!(recover(request.clone())["emission"]["code"], code);
    request["aliases"] = json!({"Examples.ℓ2_case":"base","Examples.theorem":"next"});
    let restored = recover(request);
    assert!(restored["source"].as_str().unwrap().contains("by base\n"));
    assert_eq!(restored["emission"]["names"], out["names"]);
    for bad in ["evil.command", "sorryAx", "bad»", "A B", ""] {
        reject(&source.replace("ℓ2_case", bad), "module.name");
    }
    reject(&source.replace("ℓ2_case", "theorem"), "scope.duplicate");
    reject(&source.replace("by fact", "by base"), "scope.unknown");
    reject(
        &source.replace("True.intro", "\"Examples.ℓ2_case\""),
        "module.reference",
    );
}

fn recover(candidate: serde_json::Value) -> serde_json::Value {
    mir::library::recover(&candidate.to_string()).unwrap()
}

#[test]
fn recover_construction_instances_and_both_kinds_of_branch() {
    let components = "module X
import Mathlib.Data.Real.Basic
namespace X
universe u
use Inhabited as Inhabited
use Eq.refl as reflexivity

theorem action
  implicit E : Type(u)
  instance Inhabited(E)
  let y : E
  assume _ : y = y
  show y = y ∧ y = y
proof
  first part
    by reflexivity(y)
  second part
    by reflexivity(y)
end
";
    for source in [
        EXAMPLE,
        components,
        include_str!("../../../docs/milestones/isp-hilbert-spaces/Solution.lath"),
        include_str!("../../../docs/milestones/Daugavet/Main.lath"),
    ] {
        let candidate = mir::library::compile(source).unwrap();
        let out = &candidate["emission"];
        let request = json!({"module":out["module"], "code":out["code"]});
        let result = recover(request.clone());
        assert_eq!(result["state"], "pending", "{source}");
        assert_eq!(result["verified"], false);
        assert_ne!(result["source"], source);
        assert_eq!(result["emission"]["code"], out["code"]);
        assert_eq!(result["emission"]["names"], out["names"]);
        assert_eq!(result["source"], recover(request)["source"]);
    }
}

#[test]
fn read_restricted_lean_without_a_source_map() {
    let code = "import «Basic»\nset_option autoImplicit false\nnamespace «Example»\ntheorem «zero» («item1» : ℕ) (_ : («item1» = 0)) : (∀ «x» : ℕ, ((«x» = 0) → («x» = 0))) := by\n  intro «x» «h»\n  let «y» := «x»\n  have «p» := (_root_.«Eq».«symm» «h»)\n  exact ((_root_.«Eq».«symm» «p») : («y» = 0))\nend «Example»\n";
    let mut request = json!({"code":code, "module":"Example.Zero"});
    let plain = recover(request.clone());
    assert!(plain["source"].as_str().unwrap().contains("as item2\n"));
    request["aliases"] = json!({"Extra.fact":"extra"});
    assert_eq!(recover(request.clone())["state"], "rejected");
    request["aliases"] = json!({"Eq.symm":"reverseEquality"});
    request["roles"] = json!(["let", "take", "assume"]);
    let result = recover(request.clone());
    let source = result["source"].as_str().unwrap();
    assert!(source.contains("  assume _ : item1 = 0\n"));
    assert!(source.contains("  take x\n  assume h\n  let y = x\n"));
    assert!(source.contains("  have p by reverseEquality(h)\n  by (reverseEquality(p) : y = 0)\n"));
    assert_eq!(result["emission"]["code"], code);
    for roles in [
        json!(["let"]),
        json!(["take", "take", "take"]),
        json!(["let", "take", "admit"]),
    ] {
        request["roles"] = roles;
        assert_eq!(recover(request.clone())["state"], "rejected");
    }
}

#[test]
fn unsupported_lean_does_not_produce_partial_manuscripts() {
    let out = &mir::library::compile(EXAMPLE).unwrap()["emission"];
    let original = out["code"].as_str().unwrap();
    for code in [
        original.replace("intro", "skip\n  intro"),
        original.replace(" : False)", " : True)"),
        original.replace("exact", "admit"),
        original.replace("rcases", "cases"),
        original.replace("«positive»", "«bad»\nrun_cmd"),
        original.replace("autoImplicit false", "autoImplicit true"),
        original.replace("  ·\n", ""),
        original.replace("«proposed»", &"(".repeat(1000)),
        format!("{original}#print axioms Examples.impossible\n"),
    ] {
        let result = recover(json!({"module":out["module"], "code":code}));
        assert_eq!(result["diagnostics"][0]["code"], "library.unsupported");
        assert!(result.get("source").is_none());
        assert!(result["emission"].is_null());
        assert_eq!(result["verified"], false);
    }
    let request = json!({"module":out["module"],"code":original,"source":EXAMPLE});
    assert!(mir::library::recover(&request.to_string()).is_err());
}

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
