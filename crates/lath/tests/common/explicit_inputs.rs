//! Shared public R04 manuscripts, changes and expected outcomes.

const LARGER: &str = include_str!("../../../../benchmarks/fixtures/explicit/larger.lath");
const SPLIT: &str = include_str!("../../../../benchmarks/fixtures/explicit/split_bound.lath");
const STEP: &str = include_str!("../../../../benchmarks/fixtures/explicit/step_bound.lath");
const STRICT: &str = include_str!("../../../../benchmarks/fixtures/explicit/strict_bound.lath");
const SUCCESSOR: &str = include_str!("../../../../benchmarks/fixtures/explicit/successor.lath");
const LOGIC: &str = include_str!("../../examples/explicit/logic.lath");
const SETS: &str = include_str!("../../examples/explicit/sets.lath");
const WITNESSES: &str = include_str!("../../examples/explicit/witnesses.lath");
const ALGEBRA: &str = include_str!("../../examples/explicit/algebra.lath");

pub(super) struct Case {
    pub(super) id: &'static str,
    pub(super) source: String,
    pub(super) names: &'static [&'static str],
}

fn replace(text: &str, before: &str, after: &str) -> String {
    assert_eq!(text.matches(before).count(), 1, "ambiguous edit {before}");
    text.replace(before, after)
}

pub(super) fn cases() -> Vec<Case> {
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

pub(super) fn controls() -> Vec<(&'static str, String, &'static str)> {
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
