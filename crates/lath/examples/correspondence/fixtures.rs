//! Public handwritten K02 controls. Both Lean endpoints must pass the kernel
//! independently, including the deliberately mistranslated declarations.
//! No translator, elaboration output or search result supplies the targets.

pub struct Case {
    pub id: &'static str,
    pub source: &'static str,
    pub first: &'static str,
    pub second: &'static str,
    pub accepted: bool,
}

const ORDER: &str = "theorem crossBound
  let a, b, c ∈ ℝ
  assume lower : a ≤ b
  assume upper : b < c
  show a < c
proof
  calculation
    a ≤ b by lower
      < c by upper
end";
const ORDER_FIRST: &str =
    "theorem crossBound (a b c : ℝ) (h : a ≤ b) (k : b < c) : a < c := lt_of_le_of_lt h k";
const ORDER_SECOND: &str = "theorem crossBound (x y z : ℝ) (s : x ≤ y) (t : y < z) : x < z :=
  calc
    x ≤ y := s
    _ < z := t";

const ADVANCE: &str = "define advance(n : ℕ) : ℕ = n + 1";
const ADVANCE_FIRST: &str = "noncomputable def advance (n : ℕ) : ℕ := n + 1";
const ADVANCE_SECOND: &str = "noncomputable def advance (k : Nat) : Nat := k + (1 : Nat)";

const SCALE: &str = "define scaleByTwo(x : ℝ) : ℝ = (2 : ℝ) * x";
const SCALE_FIRST: &str = "noncomputable def scaleByTwo (x : ℝ) : ℝ := (2 : ℝ) * x";
const SCALE_SECOND: &str = "noncomputable def scaleByTwo (t : Real) : Real := 2 * t";

const DOUBLING: &str = "theorem realDoubling
  let x ∈ ℝ
  show 2 * x = x + x
proof
  by doubling
end";
const DOUBLING_FIRST: &str = "theorem realDoubling (x : ℝ) : 2 * x = x + x := two_mul x";

const FUNCTION: &str = "theorem smallValue
  let f : ℕ → ℝ
  let n ∈ ℕ
  assume estimate : f(n) < (1 : ℝ)
  show f(n) < 1
proof
  by estimate
end";
const FUNCTION_FIRST: &str = "theorem smallValue (f : ℕ → ℝ) (n : ℕ) (h : f n < 1) : f n < 1 := h";

const INCLUSION: &str = "theorem preserveMember
  let A, B : Set ℝ
  let x ∈ ℝ
  assume covers : A ⊆ B
  assume member : x ∈ A
  show x ∈ B
proof
  by inclusion covers member
end";
const INCLUSION_FIRST: &str =
    "theorem preserveMember (A B : Set ℝ) (x : ℝ) (s : A ⊆ B) (h : x ∈ A) : x ∈ B := s h";

const PAIR: &str = "theorem assemble
  let P, Q : Prop
  assume hp : P
  assume hq : Q
  show P ∧ Q
proof
  by conjunction hp hq
end";
const PAIR_FIRST: &str = "theorem assemble (P Q : Prop) (p : P) (q : Q) : P ∧ Q := And.intro p q";
const PAIR_SECOND: &str = "theorem assemble (A B : Prop) (h : A) (k : B) : A ∧ B := ⟨h, k⟩";

const QUANTIFIED: &str = "theorem hasBound
  show ∀ n : ℕ, ∃ m : ℕ, n ≤ m
proof
  take n
  choose m = n
  by reflexivity
end";
const QUANTIFIED_FIRST: &str =
    "theorem hasBound : ∀ n : ℕ, ∃ m : ℕ, n ≤ m := fun n => ⟨n, le_refl n⟩";
const QUANTIFIED_SECOND: &str =
    "theorem hasBound : ∀ a : Nat, ∃ b : Nat, a ≤ b := fun x => Exists.intro x (Nat.le_refl x)";

const EMBED: &str = "define embedNat(n : ℕ) : ℝ = (↑n : ℝ)";
const EMBED_FIRST: &str = "noncomputable def embedNat (n : ℕ) : ℝ := (↑n : ℝ)";
const EMBED_SECOND: &str = "noncomputable def embedNat (k : Nat) : Real := (k : Real)";

const DEPENDENT: &str = "define shiftOnce(n : ℕ) : ℕ = n + 1
define shiftTwice(n : ℕ) : ℕ = shiftOnce(shiftOnce(n))
theorem stableShift
  let n ∈ ℕ
  show shiftTwice(n) = shiftTwice(n)
proof
  by reflexivity
end";
const DEPENDENT_FIRST: &str = "noncomputable def shiftOnce (n : ℕ) : ℕ := n + 1
noncomputable def shiftTwice (n : ℕ) : ℕ := shiftOnce (shiftOnce n)
theorem stableShift (n : ℕ) : shiftTwice n = shiftTwice n := rfl";
const DEPENDENT_SECOND: &str = "noncomputable def shiftOnce (a : Nat) : Nat := a + 1
noncomputable def shiftTwice (b : Nat) : Nat := shiftOnce (shiftOnce b)
theorem stableShift (k : Nat) : shiftTwice k = shiftTwice k := Eq.refl (shiftTwice k)";

pub fn cases() -> Vec<Case> {
    vec![
        Case {
            id: "real_order",
            source: ORDER,
            first: ORDER_FIRST,
            second: ORDER_SECOND,
            accepted: true,
        },
        Case {
            id: "nat_addition",
            source: ADVANCE,
            first: ADVANCE_FIRST,
            second: ADVANCE_SECOND,
            accepted: true,
        },
        Case {
            id: "nat_square",
            source: "define squareNat(n : ℕ) : ℕ = n ^ 2",
            first: "noncomputable def squareNat (n : ℕ) : ℕ := n ^ 2",
            second: "noncomputable def squareNat (a : Nat) : Nat := a ^ (2 : Nat)",
            accepted: true,
        },
        Case {
            id: "typed_numeral",
            source: SCALE,
            first: SCALE_FIRST,
            second: SCALE_SECOND,
            accepted: true,
        },
        // Lean can lift the proof for a real numeral out of the proposition
        // when checking the baseline definition of the claim.
        Case {
            id: "real_doubling",
            source: DOUBLING,
            first: DOUBLING_FIRST,
            second: "theorem realDoubling (a : Real) : (2 : Real) * a = a + a := two_mul a",
            accepted: true,
        },
        Case {
            id: "real_doubling_repeated",
            source: "theorem realDoubleLeft
  let x ∈ ℝ
  assume bound : 2 * x ≤ 3
  show 2 * x = x + x
proof
  by doubling
end
theorem realDoubleRight
  let y ∈ ℝ
  assume bound : y * 2 ≤ 3
  show y * 2 = y + y
proof
  by doubling
end",
            first: "theorem realDoubleLeft (x : ℝ) (_h : 2 * x ≤ 3) : 2 * x = x + x := two_mul x
theorem realDoubleRight (y : ℝ) (_k : y * 2 ≤ 3) : y * 2 = y + y := mul_two y",
            second: "theorem realDoubleLeft (a : Real) (_p : (2 : Real) * a ≤ 3) :
  2 * a = a + a := two_mul a
theorem realDoubleRight (b : Real) (_q : b * 2 ≤ (3 : Real)) :
  b * 2 = b + b := mul_two b",
            accepted: true,
        },
        Case {
            id: "typed_function",
            source: FUNCTION,
            first: FUNCTION_FIRST,
            second: "theorem smallValue (g : Nat → Real) (i : Nat) (p : g i < (1 : Real)) :
  g i < 1 := p",
            accepted: true,
        },
        Case {
            id: "set_inclusion",
            source: INCLUSION,
            first: INCLUSION_FIRST,
            second: "theorem preserveMember (S T : Set Real) (a : Real) (h : S ⊆ T) (ha : a ∈ S) :
  a ∈ T := h ha",
            accepted: true,
        },
        Case {
            id: "set_comprehension",
            source: "define nonpositive : Set ℝ = {x | x ≤ 0}",
            first: "noncomputable def nonpositive : Set ℝ := {x : ℝ | x ≤ 0}",
            second: "noncomputable def nonpositive : Set Real := {t | t ≤ (0 : Real)}",
            accepted: true,
        },
        Case {
            id: "logical_pair",
            source: PAIR,
            first: PAIR_FIRST,
            second: PAIR_SECOND,
            accepted: true,
        },
        Case {
            id: "logical_connectives",
            source: "theorem keepLaw
  let P, Q : Prop
  assume law : (¬P ∨ Q) ↔ (P → Q)
  show (¬P ∨ Q) ↔ (P → Q)
proof
  by law
end",
            first: "theorem keepLaw (P Q : Prop) (h : (¬P ∨ Q) ↔ (P → Q)) :
  (¬P ∨ Q) ↔ (P → Q) := h",
            second: "theorem keepLaw (A B : Prop) (k : (¬A ∨ B) ↔ (A → B)) :
  (¬A ∨ B) ↔ (A → B) := k",
            accepted: true,
        },
        Case {
            id: "quantified",
            source: QUANTIFIED,
            first: QUANTIFIED_FIRST,
            second: QUANTIFIED_SECOND,
            accepted: true,
        },
        Case {
            id: "natural_embedding",
            source: EMBED,
            first: EMBED_FIRST,
            second: EMBED_SECOND,
            accepted: true,
        },
        Case {
            id: "dependent_definitions",
            source: DEPENDENT,
            first: DEPENDENT_FIRST,
            second: DEPENDENT_SECOND,
            accepted: true,
        },
        // A stricter premise makes the implication weaker. Both endpoints
        // agree on the wrong theorem, even after renaming every binder.
        Case {
            id: "strengthened_assumption",
            source: ORDER,
            first: "theorem crossBound (a b c : ℝ) (h : a < b) (k : b < c) : a < c := lt_trans h k",
            second:
                "theorem crossBound (x y z : ℝ) (p : x < y) (q : y < z) : x < z := lt_trans p q",
            accepted: false,
        },
        Case {
            id: "weakened_assumption",
            source: "theorem strictChain
  let x, y, z ∈ ℝ
  assume h : x < y
  assume k : y < z
  show x < z
proof
  calculation
    x < y by h
      < z by k
end",
            first:
                "theorem strictChain (a b c : ℝ) (h : a < b) (k : b < c) : a < c := lt_trans h k",
            second: "theorem strictChain (x y z : ℝ) (h : x ≤ y) (k : y < z) :
  x < z := lt_of_le_of_lt h k",
            accepted: false,
        },
        Case {
            id: "reordered_assumptions",
            source: ORDER,
            first: "theorem crossBound (a b c : ℝ) (k : b < c) (h : a ≤ b) :
  a < c := lt_of_le_of_lt h k",
            second: ORDER_SECOND,
            accepted: false,
        },
        Case {
            id: "extra_assumption",
            source: INCLUSION,
            first: INCLUSION_FIRST,
            second: "theorem preserveMember (A B : Set ℝ) (x : ℝ) (_s : A ⊆ B) (_h : x ∈ A)
  (answer : x ∈ B) : x ∈ B := answer",
            accepted: false,
        },
        Case {
            id: "changed_goal",
            source: ORDER,
            first: "theorem crossBound (a b c : ℝ) (h : a ≤ b) (k : b < c) :
  a ≤ c := le_of_lt (lt_of_le_of_lt h k)",
            second: ORDER_SECOND,
            accepted: false,
        },
        Case {
            id: "swapped_binders",
            source: ORDER,
            first: ORDER_FIRST,
            second: "theorem crossBound (b a c : ℝ) (h : a ≤ b) (k : b < c) :
  a < c := lt_of_le_of_lt h k",
            accepted: false,
        },
        Case {
            id: "implicit_binder",
            source: PAIR,
            first: "theorem assemble {P Q : Prop} (p : P) (q : Q) : P ∧ Q := And.intro p q",
            second: PAIR_SECOND,
            accepted: false,
        },
        Case {
            id: "wrong_bound_variable",
            source: QUANTIFIED,
            first: QUANTIFIED_FIRST,
            second: "theorem hasBound : ∀ _n : ℕ, ∃ m : ℕ, m ≤ m := fun _ => ⟨0, Nat.le_refl 0⟩",
            accepted: false,
        },
        Case {
            id: "quantifier_order",
            source: QUANTIFIED,
            first: "theorem hasBound : ∃ n : ℕ, ∀ m : ℕ, n ≤ m := ⟨0, Nat.zero_le⟩",
            second: QUANTIFIED_SECOND,
            accepted: false,
        },
        Case {
            id: "changed_domain",
            source: ADVANCE,
            first: "noncomputable def advance (x : ℝ) : ℝ := x + 1",
            second: "noncomputable def advance (t : Real) : Real := t + 1",
            accepted: false,
        },
        Case {
            id: "function_codomain",
            source: FUNCTION,
            first: FUNCTION_FIRST,
            second: "theorem smallValue (f : ℕ → ℕ) (n : ℕ) (h : f n < 1) : f n < 1 := h",
            accepted: false,
        },
        Case {
            id: "changed_body",
            source: ADVANCE,
            first: "noncomputable def advance (n : ℕ) : ℕ := n * 1",
            second: "noncomputable def advance (n : ℕ) : ℕ := n * 1",
            accepted: false,
        },
        Case {
            id: "wrong_literal",
            source: SCALE,
            first: SCALE_FIRST,
            second: "noncomputable def scaleByTwo (x : ℝ) : ℝ := 3 * x",
            accepted: false,
        },
        // The second theorem is true. Its left operand already differs
        // at the numeral before comparison reaches the right operand.
        Case {
            id: "real_doubling_changed",
            source: DOUBLING,
            first: DOUBLING_FIRST,
            second: "theorem realDoubling (x : ℝ) : 1 * x = x := one_mul x",
            accepted: false,
        },
        Case {
            id: "changed_dependency_body",
            source: DEPENDENT,
            first: "noncomputable def shiftOnce (n : ℕ) : ℕ := n + 1
noncomputable def shiftTwice (n : ℕ) : ℕ := shiftOnce n
theorem stableShift (n : ℕ) : shiftTwice n = shiftTwice n := rfl",
            second: DEPENDENT_SECOND,
            accepted: false,
        },
        Case {
            id: "altered_cast",
            source: EMBED,
            first: EMBED_FIRST,
            second: "noncomputable def embedNat (n : ℕ) : ℝ := (↑(n + 1) : ℝ)",
            accepted: false,
        },
        // Keep the same head and operands. Change only the dictionary.
        Case {
            id: "foreign_cast_instance",
            source: EMBED,
            first: "noncomputable def embedNat (n : ℕ) : ℝ := @Nat.cast ℝ ⟨fun _ => 0⟩ n",
            second: EMBED_SECOND,
            accepted: false,
        },
        Case {
            id: "foreign_instance",
            source: ADVANCE,
            first: ADVANCE_FIRST,
            second:
                "noncomputable def advance (n : ℕ) : ℕ := @HAdd.hAdd ℕ ℕ ℕ ⟨fun a b => a * b⟩ n 1",
            accepted: false,
        },
        Case {
            id: "foreign_numeral_instance",
            source: ADVANCE,
            first: "noncomputable def advance (n : ℕ) : ℕ := n + @OfNat.ofNat ℕ 1 ⟨4⟩",
            second: ADVANCE_SECOND,
            accepted: false,
        },
        // A beta-reducible lift still changes the universe parameter list.
        Case {
            id: "extra_universe",
            source: ADVANCE,
            first: ADVANCE_FIRST,
            second: "noncomputable def advance.{u} (n : ℕ) : ℕ := (ULift.up.{u} (n + 1)).down",
            accepted: false,
        },
    ]
}
