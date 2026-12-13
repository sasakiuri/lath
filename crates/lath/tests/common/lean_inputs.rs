//! Shared public T01 sources and their ordered declaration and proof expectations.

macro_rules! doc {
    ($body:literal) => {
        concat!("import Mathlib.Data.Real.Basic\n\n", $body, "\n")
    };
}

pub(super) const LARGER: &str = include_str!("../../../../examples/larger.lean");
pub(super) const SPLIT: &str = include_str!("../../../../examples/split_bound.lean");
pub(super) const STEP: &str = include_str!("../../../../examples/step_bound.lean");
pub(super) const STRICT: &str = include_str!("../../../../examples/strict_bound.lean");
pub(super) const SUCCESSOR: &str = include_str!("../../../../examples/successor.lean");
pub(super) const WRAPPED:&str = "import Mathlib.Data.Real.Basic\r\n\r\n-- π and #eval are inert here\r\nlemma t01Wrapped (n : ℕ)\r\n  (h : n ≤ 1) : n ≤ 1 := by exact h -- trailing comment\r\n";
pub(super) const CONTROL: &str = doc!("theorem t01Session (x : ℕ) : x = x := rfl");

// Handwritten inventory, in source order. Each entry records Lean source
// form, declaration name, proof layout and an expected constant in its body.
pub(super) type Entry = (&'static str, &'static str, &'static str, &'static str);
type Case = (&'static str, &'static str, &'static [Entry]);
pub(super) const VALID: &[Case] = &[
    (
        "larger",
        LARGER,
        &[(
            "theorem",
            "larger",
            "intro refine calc link",
            "Exists.intro",
        )],
    ),
    (
        "split",
        SPLIT,
        &[(
            "theorem",
            "split_bound",
            "rcases case calc link link case calc link link",
            "lt_or_eq_of_le",
        )],
    ),
    (
        "step",
        STEP,
        &[(
            "theorem",
            "step_bound",
            "intro induction case calc link case calc link",
            "Nat.succ_le_succ",
        )],
    ),
    (
        "strict",
        STRICT,
        &[("theorem", "strict_bound", "calc link link", "Trans.trans")],
    ),
    (
        "successor",
        SUCCESSOR,
        &[
            ("def", "bump", "definition", "HAdd.hAdd"),
            ("theorem", "bump_larger", "calc link link", "bump"),
        ],
    ),
    (
        "direct",
        doc!("lemma t01Direct (a b c : ℝ) (h : a ≤ b) (k : b < c) : a < c := lt_of_le_of_lt h k"),
        &[("lemma", "t01Direct", "direct", "lt_of_le_of_lt")],
    ),
    (
        "refl",
        CONTROL,
        &[("theorem", "t01Session", "direct", "rfl")],
    ),
    (
        "quoted",
        doc!("theorem «t01Quoted» («x» : ℝ) : «x» = «x» := by rfl"),
        &[("theorem", "t01Quoted", "rfl", "Eq.refl")],
    ),
    (
        "indented",
        doc!("lemma t01Indented (n : ℕ) : n = n := by\n  rfl"),
        &[("lemma", "t01Indented", "rfl", "Eq.refl")],
    ),
    (
        "wrapped",
        WRAPPED,
        &[("lemma", "t01Wrapped", "exact", "LE.le")],
    ),
    (
        "intro",
        doc!("theorem t01Intro : ∀ x : ℕ, x = x := by\n  intro x\n  exact rfl"),
        &[("theorem", "t01Intro", "intro exact", "rfl")],
    ),
    (
        "predicate",
        doc!("def t01Same (n : ℕ) : Prop := n = n"),
        &[("def", "t01Same", "definition", "Eq")],
    ),
    (
        "cast",
        doc!("noncomputable def t01Lift (n : ℕ) : ℝ := (↑n : ℝ)"),
        &[("def", "t01Lift", "definition", "Nat.cast")],
    ),
    (
        "comprehension",
        doc!("noncomputable def t01Points : Set ℝ := {x | x < 1}"),
        &[("def", "t01Points", "definition", "setOf")],
    ),
    (
        "intersection",
        doc!("theorem t01Member (A B : Set ℕ) (x : ℕ) (h : x ∈ A ∩ B) : x ∈ A := And.left h"),
        &[("theorem", "t01Member", "direct", "And.left")],
    ),
    (
        "conjunction",
        doc!("theorem t01Pair (A B : Prop) (ha : A) (hb : B) : A ∧ B := And.intro ha hb"),
        &[("theorem", "t01Pair", "direct", "And.intro")],
    ),
    (
        "tuple",
        doc!("theorem t01Tuple (P Q : Prop) (h : P) (k : Q) : P ∧ Q := ⟨h, k⟩"),
        &[("theorem","t01Tuple","direct","And.intro")],
    ),
    (
        "nested_application",
        doc!("theorem t01Symmetry (a b : ℕ) (h : a = b) : a = b := Eq.symm (Eq.symm h)"),
        &[("theorem","t01Symmetry","direct","Eq.symm")],
    ),
    (
        "calculation_terms",
        doc!("theorem t01Calc (n : ℕ) : n = n := by\n  calc\n    n = n := by exact rfl\n    _ = n := by rfl"),
        &[("theorem","t01Calc","calc link link","Trans.trans")],
    ),
    (
        "function",
        doc!("theorem t01Function (f : ℕ → ℝ) (x : ℕ) : f x = f x := by exact rfl"),
        &[("theorem", "t01Function", "exact", "rfl")],
    ),
];

pub(super) fn unsupported() -> Vec<(&'static str, String)> {
    let mut cases: Vec<_> = [
        ("empty", ""),
        (
            "reserved_local",
            doc!("theorem local (n : ℕ) : n = n := rfl"),
        ),
        ("reserved_class", doc!("def class (n : ℕ) : Prop := n = n")),
        (
            "reserved_infix",
            doc!("lemma t (infix : ℕ) : infix = infix := rfl"),
        ),
        (
            "forward_ref",
            doc!("theorem t (n : ℕ) : n = n := later n\ntheorem later (n : ℕ) : n = n := rfl"),
        ),
        ("shadow", doc!("def t (n : ℕ) (n : ℕ) : Prop := n = n")),
        (
            "bad_tuple",
            doc!("theorem t (P : Prop) (h : P) : P ∧ P := ⟨h, sorry⟩"),
        ),
        (
            "bad_cast",
            doc!("noncomputable def t (n : ℕ) : ℝ := (↑n : ℕ)"),
        ),
        (
            "bad_set",
            doc!("noncomputable def t : Set ℕ := {x | y = 1}"),
        ),
        (
            "bad_function",
            doc!("theorem t (f : ℕ → ℝ) (x : ℕ) : f x = g x := by exact rfl"),
        ),
        (
            "bad_power",
            doc!("noncomputable def t (x : ℝ) : ℝ := x ^ 3"),
        ),
        (
            "bad_reflexivity",
            doc!("theorem t (n : ℕ) : n = n := by rfl sorry"),
        ),
        (
            "late_directive",
            doc!("lemma t (n : ℕ) : n = n := rfl\nnoncomputable def t2 : ℕ := 0\nrun_cmd pure ()"),
        ),
        ("no_import", "theorem t : (0 : ℕ) = 0 := rfl"),
        (
            "wrong_import",
            "import Mathlib\n\ntheorem t : (0 : ℕ) = 0 := rfl",
        ),
        (
            "extra_import",
            doc!("import Lean\ntheorem t : (0 : ℕ) = 0 := rfl"),
        ),
        (
            "suffix_import",
            "import Mathlib.Data.Real.Basic.Extra\n\ntheorem t : (0 : ℕ) = 0 := rfl",
        ),
        ("no_declaration", "import Mathlib.Data.Real.Basic\n"),
        ("axiom", doc!("axiom bad : False")),
        ("opaque", doc!("opaque bad : ℕ := 0")),
        ("unsafe", doc!("unsafe def bad : ℕ := 0")),
        ("instance", doc!("instance bad : Inhabited ℕ := ⟨0⟩")),
        ("modifier", doc!("@[simp] theorem t (n : ℕ) : n = n := rfl")),
        (
            "namespace",
            doc!("namespace X\ntheorem t (n : ℕ) : n = n := rfl\nend X"),
        ),
        (
            "options",
            doc!("set_option autoImplicit true\ntheorem t : x = x := rfl"),
        ),
        ("initializer", doc!("initialize sample : Nat ← pure 0")),
        ("macro", doc!("macro \"sample\" : term => `(0)")),
        ("directive", doc!("#eval 2 + 2")),
        (
            "after_valid",
            doc!("theorem ok (n : ℕ) : n = n := rfl\n#check Nat"),
        ),
        (
            "duplicate",
            doc!("theorem t (n : ℕ) : n = n := rfl\nlemma t (n : ℕ) : n = n := rfl"),
        ),
        (
            "after_comment",
            doc!("theorem ok (n : ℕ) : n = n := rfl -- π\n  #eval 1"),
        ),
        (
            "block_comment",
            doc!("/- comment -/ theorem t (n : ℕ) : n = n := rfl"),
        ),
        (
            "smuggled",
            doc!("theorem t (n : ℕ) : n = n := rfl; #eval 1"),
        ),
        ("admission", doc!("theorem t (n : ℕ) : n = n := by sorry")),
        ("alias", doc!("lemma t (n : ℕ) : n = n := by admit")),
        (
            "admission_term",
            doc!("lemma t (n : ℕ) : n = n := sorryAx _ true"),
        ),
        (
            "quoted_head",
            doc!("lemma t (n : ℕ) : n = n := «sorryAx» _ true"),
        ),
        (
            "nested",
            doc!("theorem t (n : ℕ) : n = n := by exact Eq.symm (by sorry)"),
        ),
        (
            "native",
            doc!("theorem t : (1 : ℕ) = 1 := by native_decide"),
        ),
        (
            "tactic",
            doc!("theorem t (n : ℕ) : n = n := by run_tac pure ()"),
        ),
        (
            "embedded",
            doc!("theorem t (n : ℕ) : n = n := by exact run_elab pure ()"),
        ),
        (
            "tactic_term",
            doc!("noncomputable def t (n : ℕ) : ℕ := by exact n"),
        ),
        ("def_type", doc!("def t : IO Unit := pure ()")),
        ("def_body", doc!("def t (n : ℕ) : Prop := sorry")),
        (
            "quoted_injection",
            doc!("theorem «x\n#eval 0» (n : ℕ) : n = n := rfl"),
        ),
        ("literal", doc!("def t : ℕ := 0\0#eval 0")),
        ("unfinished", doc!("theorem t (n : ℕ) : n = n := by")),
        (
            "refl_tail",
            doc!("theorem t (n : ℕ) : n = n := by rfl\n  done"),
        ),
        (
            "refl_trailing",
            doc!("lemma t (n : ℕ) : n = n := by\n  rfl\n  done"),
        ),
        ("no_reason", doc!("theorem t (n : ℕ) : n = n := by exact")),
        (
            "broken_header",
            doc!("lemma t (n : ℕ)\n  (h : n = n : n = n := h"),
        ),
        (
            "placeholder",
            doc!("theorem t (n : ℕ) : n = n := by exact ?_"),
        ),
        (
            "hidden_direct",
            doc!("theorem t (n : ℕ) : n = n := Lean.ofReduceBool rfl"),
        ),
    ]
    .into_iter()
    .map(|(id, source)| (id, source.to_owned()))
    .collect();
    for (id, source, from, to) in [
        ("no_intro_name", LARGER, "intro x", "intro"),
        ("witness_admission", LARGER, "?_", "sorry"),
        ("branch_tactic", SPLIT, "rcases", "cases"),
        ("branch_extra", SPLIT, "hlt | heq", "hlt | heq | hidden"),
        (
            "induction_rule",
            STEP,
            "induction n with",
            "induction n using Nat.rec with",
        ),
        (
            "case_tactic",
            STEP,
            "| zero =>",
            "| zero => run_tac pure ()",
        ),
        (
            "calc_tactic",
            STRICT,
            "_ < c := hbc",
            "_ < c := by assumption",
        ),
        ("empty_link", STRICT, "_ < c := hbc", "_ < c :="),
        ("def_command", SUCCESSOR, "x + 1", "run_elab pure ()"),
    ] {
        assert!(source.contains(from));
        cases.push((id, source.replacen(from, to, 1)));
    }
    cases.push((
        "long_name",
        format!(
            "import Mathlib.Data.Real.Basic\nlemma {} (n : ℕ) : n = n := rfl",
            "x".repeat(129)
        ),
    ));
    cases.push((
        "long_number",
        format!(
            "import Mathlib.Data.Real.Basic\nnoncomputable def t : ℕ := {}",
            "1".repeat(257)
        ),
    ));
    cases.push((
        "deep_term",
        format!(
            "import Mathlib.Data.Real.Basic\nnoncomputable def t : ℕ := {}0{}",
            "(".repeat(50),
            ")".repeat(50)
        ),
    ));
    cases.push((
        "oversize",
        format!("-- {}\n{CONTROL}", "x".repeat(1_048_576)),
    ));
    cases
}
