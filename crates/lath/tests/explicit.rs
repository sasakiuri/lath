//! Public controls for explicit proofs. Keep the expected inventories and
//! proof choices independent of the generated program.
#![cfg(target_os = "linux")]

use lath_preview::{explicit, mir};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

const LARGER: &str = include_str!("../../../benchmarks/fixtures/explicit/larger.lath");
const SPLIT: &str = include_str!("../../../benchmarks/fixtures/explicit/split_bound.lath");
const STEP: &str = include_str!("../../../benchmarks/fixtures/explicit/step_bound.lath");
const STRICT: &str = include_str!("../../../benchmarks/fixtures/explicit/strict_bound.lath");
const SUCCESSOR: &str = include_str!("../../../benchmarks/fixtures/explicit/successor.lath");
const LOGIC: &str = include_str!("../examples/explicit/logic.lath");
const SETS: &str = include_str!("../examples/explicit/sets.lath");
const WITNESSES: &str = include_str!("../examples/explicit/witnesses.lath");
const ALGEBRA: &str = include_str!("../examples/explicit/algebra.lath");

struct Case {
    id: &'static str,
    source: String,
    names: &'static [&'static str],
}

fn replace(text: &str, before: &str, after: &str) -> String {
    assert_eq!(text.matches(before).count(), 1, "ambiguous edit {before}");
    text.replace(before, after)
}

fn cases() -> Vec<Case> {
    let algebra = &[
        "unitNat",
        "squareProduct",
        "successorBound",
        "splitWeakOrder",
        "combineLinks",
        "composedRules",
        "applyAtTwoPoints",
        "preserveChoice",
    ];
    vec![
        Case {
            id: "larger",
            source: LARGER.into(),
            names: &["larger"],
        },
        Case {
            id: "split_bound",
            source: SPLIT.into(),
            names: &["split_bound"],
        },
        Case {
            id: "step_bound",
            source: STEP.into(),
            names: &["step_bound"],
        },
        Case {
            id: "strict_bound",
            source: STRICT.into(),
            names: &["strict_bound"],
        },
        Case {
            id: "successor",
            source: SUCCESSOR.into(),
            names: &["bump", "bump_larger"],
        },
        Case {
            id: "logic",
            source: LOGIC.replace('\n', "\r\n"),
            names: &[
                "exchangeConjuncts",
                "recoverBothDirections",
                "exchangeAlternatives",
                "removeDoubleNegation",
                "deriveNegation",
                "eliminateFalse",
            ],
        },
        Case {
            id: "sets",
            source: SETS.into(),
            names: &[
                "positiveImage",
                "intersectionInUnion",
                "embedNatural",
                "raiseReal",
                "aboveZero",
                "positiveSet",
                "positiveComposition",
            ],
        },
        Case {
            id: "witnesses",
            source: WITNESSES.into(),
            names: &[
                "transportExistence",
                "explicitBound",
                "seedWitness",
                "reuseWitness",
                "citeWitness",
            ],
        },
        Case {
            id: "algebra",
            source: ALGEBRA.into(),
            names: algebra,
        },
        Case {
            id: "alternate_choice",
            source: replace(ALGEBRA, "by Lean chosen", "by Lean unused"),
            names: algebra,
        },
    ]
}

fn span(value: &Value) -> [usize; 2] {
    serde_json::from_value(value.clone()).unwrap()
}

fn origins(case: &Case, report: &Value) {
    let graph = &report["resolution"]["mir"];
    let emission = &report["emission"];
    assert_eq!(emission["names"], json!(case.names));
    let code = emission["code"].as_str().unwrap();
    let syntax = graph["syntax"].as_array().unwrap();
    let mut ranges = BTreeMap::new();
    for node in syntax {
        ranges.insert(node["id"].as_str().unwrap(), &node["span"]);
    }
    // The declaration wrapper carries visibility and the full source range.
    for wrapper in syntax.iter().filter(|s| s["kind"] == "declaration") {
        let owner = wrapper["children"]
            .as_array()
            .unwrap()
            .last()
            .unwrap()
            .as_str()
            .unwrap();
        ranges.insert(owner, &wrapper["span"]);
    }
    let rows = emission["origins"].as_array().unwrap();
    let mut positions = BTreeMap::new();
    for row in rows {
        let id = row["id"].as_str().unwrap();
        let [a, b] = span(&row["source"]);
        let [c, d] = span(&row["generated"]);
        assert!(a < b && case.source.get(a..b).is_some(), "{id}");
        assert!(c < d && code.get(c..d).is_some(), "{id}");
        assert_eq!(code[c..d].trim(), &code[c..d], "{id}");
        assert!(positions.insert(id, row).is_none(), "duplicate {id}");
    }
    let nodes = graph["nodes"].as_array().unwrap();
    let mut expected = BTreeSet::new();
    let mut previous = 0;
    for node in nodes {
        let Some(kind @ ("declaration" | "step" | "branch" | "reason")) = node["kind"].as_str()
        else {
            continue;
        };
        let id = node["id"].as_str().unwrap();
        assert!(expected.insert(id));
        let row = positions[id];
        assert_eq!(
            &row["source"],
            ranges[node["origin"].as_str().unwrap()],
            "{id}"
        );
        let [start, end] = span(&row["generated"]);
        let text = &code[start..end];
        if kind == "declaration" {
            assert!(previous <= start);
            previous = end;
            let name = node["name"].as_str().unwrap();
            assert!(
                text.starts_with(&format!("theorem «{name}»"))
                    || text.starts_with(&format!("noncomputable def «{name}»")),
                "{text}"
            );
        }
        if kind == "reason" {
            let line = code[..start].rsplit('\n').next().unwrap();
            assert!(
                line.ends_with("exact ") || line.ends_with(" := "),
                "{line}|{text}"
            );
            assert!(!text.contains('\n') && code[end..].starts_with('\n'));
            // Match the authored evidence, including two interchangeable
            // local proofs of the same proposition and nested arguments.
            match node["value"].as_str().unwrap() {
                "Lean chosen" => assert_eq!(text, "«chosen»"),
                "Lean unused" => assert_eq!(text, "«unused»"),
                "Lean transfer ( bridge original )" => {
                    assert_eq!(text, "«transfer» («bridge» «original»)")
                }
                "implication atPoint inside" => assert_eq!(text, "«atPoint» «inside»"),
                "inclusion subset member" => assert_eq!(text, "«subset» «member»"),
                "contradiction twice denied" => assert_eq!(text, "«twice» «denied»"),
                _ => (),
            }
        }
    }
    assert_eq!(expected, positions.keys().copied().collect());
    for edge in graph["edges"].as_array().unwrap() {
        if matches!(edge["role"].as_str(), Some("step" | "branch" | "reason")) {
            let parent = positions[edge["from"].as_str().unwrap()];
            let child = positions[edge["to"].as_str().unwrap()];
            for side in ["source", "generated"] {
                let [a, b] = span(&parent[side]);
                let [c, d] = span(&child[side]);
                assert!(a <= c && d <= b, "escaping {side} range for {edge}");
            }
        }
    }
}

#[test]
fn public_sources_and_origin_maps() {
    let mut forms = BTreeSet::new();
    for case in cases() {
        let report = explicit::compile(&case.source, case.id);
        assert_eq!(report["verified"], false);
        assert!(report["audit"].is_null());
        assert_eq!(
            report["state"], "pending",
            "{} {}",
            case.id, report["diagnostics"]
        );
        assert_eq!(report["diagnostics"], json!([]));
        assert_eq!(
            report["resolution"],
            mir::resolve(&case.source, case.id).unwrap()
        );
        origins(&case, &report);
        for node in report["resolution"]["mir"]["nodes"].as_array().unwrap() {
            if node["kind"] == "step" {
                forms.insert(node["form"].as_str().unwrap().to_owned());
            }
        }
    }
    let required = [
        "assume",
        "by",
        "cases",
        "chain",
        "choose",
        "comparison",
        "contradiction",
        "directions",
        "have",
        "induction",
        "obtain",
        "parts",
        "prove",
        "take",
    ];
    assert_eq!(forms, required.into_iter().map(str::to_owned).collect());
    for (id, source, reason) in controls() {
        let report = explicit::compile(&source, id);
        assert_eq!(report["verified"], false);
        if reason == "rejected" {
            // A Lean-valid statement can still have an invalid submitted proof.
            assert_eq!(
                report["state"], "pending",
                "{id}: {}",
                report["diagnostics"]
            );
        } else {
            rejection(&report, id, reason);
            assert!(report["emission"].is_null());
        }
    }
}

fn controls() -> Vec<(&'static str, String, &'static str)> {
    vec![
        (
            "wrong_premise",
            replace(STRICT, "by hab", "by hbc"),
            "proof.reason_type_mismatch",
        ),
        (
            "reversed_subset",
            replace(SETS, "A ⊆ B", "B ⊆ A"),
            "proof.inclusion",
        ),
        (
            "escaped_branch",
            replace(LOGIC, "by hq", "by hp"),
            "scope.unbound",
        ),
        (
            "changed_witness",
            replace(WITNESSES, "choose k", "choose k + 1"),
            "proof.reason_type_mismatch",
        ),
        (
            "early_witness",
            replace(WITNESSES, "choose y = x", "choose y = y"),
            "scope.unbound",
        ),
        (
            "swapped_pair",
            replace(LOGIC, "conjunction p q", "conjunction q p"),
            "proof.reason_type_mismatch",
        ),
        (
            "wrong_part",
            replace(
                LOGIC,
                "by second conjunct pair\n    second part",
                "by first conjunct pair\n    second part",
            ),
            "proof.reason_type_mismatch",
        ),
        (
            "wrong_direction",
            replace(
                LOGIC,
                "by backward direction link",
                "by forward direction link",
            ),
            "proof.reason_type_mismatch",
        ),
        (
            "wrong_choice",
            replace(LOGIC, "prove right", "prove left"),
            "proof.reason_type_mismatch",
        ),
        (
            "wrong_contradiction",
            replace(LOGIC, "twice denied", "denied twice"),
            "proof.negation",
        ),
        (
            "wrong_induction",
            replace(ALGEBRA, "by monotonicity of the successor", "by prior"),
            "proof.reason_type_mismatch",
        ),
        (
            "chain_gap",
            replace(ALGEBRA, "b ≤ c by bound", "a ≤ c by bound"),
            "proof.chain_gap",
        ),
        (
            "changed_body",
            replace(SUCCESSOR, "= x + 1", "= x + 2"),
            "rejected",
        ),
        (
            "wrong_application",
            replace(LARGER, "lt_add_one x", "lt_add_one (x + 1)"),
            "rejected",
        ),
        (
            "unknown_name",
            replace(STRICT, "by hab", "by missing"),
            "scope.unbound",
        ),
        (
            "capture",
            replace(SETS, "assume member", "assume subset"),
            "scope.capture",
        ),
        (
            "unapproved_axiom",
            format!("axiom outside\nshow ⊥\nend\n{STRICT}"),
            "axiom.unapproved",
        ),
        (
            "command",
            replace(STRICT, "by hab", "by exact hab"),
            "syntax.invalid",
        ),
        (
            "ambiguous_argument",
            "theorem ambiguous\nshow (0 : ℕ) ≤ 0\nproof\nby Lean le_refl 0\nend".into(),
            "type.ambiguous",
        ),
        (
            "named_hole",
            replace(STRICT, "by hab", "by ?gap"),
            "proof.hole",
        ),
        ("sorry", replace(STRICT, "by hab", "by sorry"), "proof.hole"),
        ("admit", replace(STRICT, "by hab", "by admit"), "proof.hole"),
        (
            "unfinished_dependency",
            replace(WITNESSES, "by reflexivity", "by ?missing"),
            "proof.incomplete_dependency",
        ),
    ]
}

fn rejection(report: &Value, id: &str, reason: &str) {
    let state = match reason {
        "proof.hole" | "proof.incomplete_dependency" => "incomplete",
        _ => "rejected",
    };
    let issues = &report["diagnostics"];
    assert_eq!(report["verified"], false, "{id}");
    assert_ne!(report["audit"]["audited"], true, "{id}");
    assert_eq!(report["state"], state, "{id}: {issues}");
    assert!(
        issues
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == reason),
        "{id}: {issues}"
    );
    if reason == "rejected" {
        for stage in ["first", "second"] {
            assert_eq!(report[stage]["result"]["status"], "rejected", "{id}");
        }
    }
}

#[cfg(feature = "qualification")]
fn audit(case: &Case, report: &Value) {
    use sha2::{Digest, Sha256};
    use std::fmt::Write;
    let digest = |text: &str| {
        let mut out = String::new();
        for byte in Sha256::digest(text.as_bytes()) {
            write!(out, "{byte:02x}").unwrap();
        }
        out
    };
    let checked = &report["audit"];
    assert_eq!(checked["audited"], true);
    let comparison = &checked["comparison"];
    assert_eq!(comparison["corresponds"], true);
    assert_eq!(comparison["unit"], case.id);
    assert_eq!(comparison["revision"], digest(&case.source));
    assert_eq!(comparison["openHoles"], json!([]));
    let emission = &report["emission"];
    for endpoint in ["first", "second"] {
        assert_eq!(report[endpoint]["result"]["status"], "accepted");
        assert_eq!(
            report[endpoint]["request"]["params"]["names"],
            emission["names"]
        );
        assert_eq!(
            report[endpoint]["request"]["params"]["code"],
            emission["code"]
        );
        assert_eq!(
            comparison[endpoint],
            digest(emission["code"].as_str().unwrap())
        );
    }
    let inventories = &checked["inventories"];
    for stage in ["baseline", "resolved", "first", "second"] {
        let inventory = inventories[stage].as_object().unwrap();
        for &name in case.names {
            assert!(inventory.contains_key(name), "{stage}/{name}");
        }
        for entry in inventory.values() {
            let deps = entry["dependencies"].as_array().unwrap();
            assert!(!deps.contains(&json!("sorryAx")));
            for axiom in entry["axioms"].as_array().unwrap() {
                assert!(matches!(
                    axiom.as_str(),
                    Some("propext" | "Classical.choice" | "Quot.sound")
                ));
                assert!(deps.contains(axiom));
            }
        }
    }
    assert_eq!(inventories["first"], inventories["second"]);
    let roots = &inventories["first"];
    for (claim, dependency) in [
        ("bump_larger", "bump"),
        ("positiveComposition", "embedNatural"),
        ("positiveComposition", "aboveZero"),
        ("reuseWitness", "seedWitness"),
        ("citeWitness", "seedWitness"),
        ("squareProduct", "unitNat"),
    ] {
        if case.names.contains(&claim) {
            assert!(
                roots[claim]["dependencies"]
                    .as_array()
                    .unwrap()
                    .contains(&json!(dependency)),
                "{claim} missing {dependency}"
            );
        }
    }
    if case.id == "logic" {
        assert!(roots["removeDoubleNegation"]["axioms"]
            .as_array()
            .unwrap()
            .contains(&json!("Classical.choice")));
    }
}

#[cfg(feature = "qualification")]
#[test]
fn explicit_proofs_and_rejections() {
    use lath_preview::worker::Worker;
    use std::time::Duration;

    let mut worker = Worker::start(Duration::from_secs(180)).unwrap();
    for case in cases() {
        let report = explicit::verify(&mut worker, &case.source, case.id);
        assert_eq!(
            report["state"],
            "verified",
            "{}: {}\n{}",
            case.id,
            report["diagnostics"],
            report["emission"]["code"].as_str().unwrap_or("")
        );
        assert_eq!(report["verified"], true);
        assert_eq!(report["diagnostics"], json!([]));
        assert_eq!(
            report["emission"],
            explicit::compile(&case.source, case.id)["emission"]
        );
        origins(&case, &report);
        audit(&case, &report);
        println!("R04 {} verified", case.id);
    }
    for (id, source, reason) in controls() {
        let report = explicit::verify(&mut worker, &source, id);
        rejection(&report, id, reason);
        println!("R04 {id} {}", report["state"].as_str().unwrap());
    }
}
