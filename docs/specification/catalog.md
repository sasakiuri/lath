# Mathematical catalog v1

This is the closed catalog for the [v1 manuscript grammar](grammar.toml).
The [current compiler](../spec.md) accepts only part of it.
[Public signatures and method examples](../../tools/spec_catalog.py) fix the
typing decisions. The elaboration boundary is Lean 4.19.0 with
`Mathlib.Data.Real.Basic` at the revision in [lake-manifest.json](../../lake-manifest.json),
with `autoImplicit` disabled and no additional instances or notation.
Changing that environment requires a new binding review.

The Rust preview also implements [real scalar](real-scalars.md),
[integer](integers.md) and [rational](rationals.md) extensions. `PREVIEW_SIGNATURES` lists their
combined signatures. The tables below and `SIGNATURES` retain the base
catalog for reproducible evaluation of the public v1 fixtures.

## Types and resolution

Let T, U and V range independently over ℕ and ℝ, interpreted by Lean's
`Nat` and `Real` in `Type 0`. Every repeated letter in one signature requires
the same type. Terms can denote scalars, sets of scalars or total unary
functions from scalars to scalars. A proposition has type `Prop`. A unary
predicate has signature T → Prop. Only fixed names and applications are
available for predicates. Quantifiers bind scalars.

Resolve references in lexical scope and collect constraints from operands,
annotations, parent expressions, declared result types and proof goals.
Check an annotation against the operand's type. Record both the inferred
and required types at each operation. If a direct constraint determines a
numeral's type, use that type. For a standalone numeric proposition without
such a constraint, a unique scalar domain among in-scope scalar binders
determines its numerals. Thus `0 < 1` under `let n ∈ ℕ` means a comparison in
ℕ. In an empty or mixed context write `(0 : ℕ) < 1` or `(0 : ℝ) < 1`.
Emit the type explicitly where Lean might default a numeral differently.

Require exactly one applicable signature and its catalog instance.
Reject contradictory constraints, ambiguity or an unknown operation.
Report candidate domains, the conflicting operand spans and the required
annotation for an unresolved choice. A local replacement instance is a
change in meaning even if it produces the same printed expression.
Preserve the fully elaborated head, universes, implicit parameters and
instance arguments on every occurrence, including proof terms.

## Arithmetic and order

Only the standard arithmetic and linear order of each scalar domain are
available. The table gives the head and the complete instance path, with
the scalar parameter understood. In the square rule the exponent is the
natural literal 2 for both bases.

| Signature | Lean head | ℕ instance | ℝ instance |
| --- | --- | --- | --- |
| T + T → T | `HAdd.hAdd` | `instHAdd` via `instAddNat` | `instHAdd` via `Real.instAdd` |
| T \* T → T | `HMul.hMul` | `instHMul` via `instMulNat` | `instHMul` via `Real.instMul` |
| T ^ 2 → T | `HPow.hPow` | `instHPow` via `Monoid.toNatPow` and `Nat.instMonoid` | `instHPow` via `Monoid.toNatPow` and `Real.instMonoid` |
| T ≤ T → Prop | `LE.le` | `instLENat` | `Real.instLE` |
| T < T → Prop | `LT.lt` | `instLTNat` | `Real.instLT` |
| Decimal natural literal k at T | `OfNat.ofNat` | `instOfNatNat k` | For 0 use `Zero.toOfNat0` via `Real.instZero`. For 1 use `One.toOfNat1` via `Real.instOne`. For k ≥ 2 use `instOfNatAtLeastTwo` via `Real.instNatCast` and `instNatAtLeastTwo` at k − 2. |

The index of `OfNat.ofNat` is a raw `nat_lit`. Retain it exactly. The
resolved type of a numeral is independent of the type of that index.

The base catalog has one explicit embedding, `(↑n : ℝ)` or
`(↑(t : ℕ) : ℝ)`, with head `Nat.cast` and instance `Real.instNatCast`.
Check the entire operand at ℕ and produce ℝ. Preserve its source range,
operand tree and direction. For `n : ℕ` and `x : ℝ`, accept `(↑n : ℝ) + x`.
Reject `n + x`, `(n : ℝ)` and `(↑x : ℝ)`. An annotation cannot introduce
a cast. A cast of a sum and a sum of casts are distinct terms. A proof
relating them cannot authorize a silent change during conversion.

The [rational extension](rationals.md#embedding-into-the-reals) also
permits `Rat.cast` with `Real.instRatCast` when the operand specifies ℚ.
It preserves the source type of the complete argument.

## Sets, functions and logic

| Signature | Interpretation and conditions |
| --- | --- |
| T ∈ Set T → Prop | `Membership.mem` with `Set.instMembership`. The Lean arguments are the set followed by the element. A type binder such as `x ∈ ℝ` introduces only a variable. |
| Set T ⊆ Set T → Prop | `HasSubset.Subset` with `Set.instHasSubset`. Evidence takes membership in the left set to membership in the right set at the same element. |
| Set T ∪ Set T → Set T | `Union.union` with `Set.instUnion`. Membership requires a disjunction. |
| Set T ∩ Set T → Set T | `Inter.inter` with `Set.instInter`. Membership requires a conjunction. |
| `{x \| P(x)}` at Set T | `setOf` of the predicate on T. Scope x over P only. |
| Application of T → U or T → Prop to T | Ordinary application with result U or Prop respectively. Check the argument at the exact domain. |
| (U → V) ∘ (T → U) → (T → V) | `Function.comp` with parameters T, U and V, followed by the outer and inner functions. |
| D = D → Prop | `Eq` at identical D chosen from T, Set T and T → U. Preserve the exact type and argument order. |
| ⊥, ¬, ∧, ∨, →, ↔ | `False`, `Not`, `And`, `Or`, a nondependent proposition binder and `Iff`. All inputs and results are propositions. |
| ∀ x at T, ∃ x at T | A dependent proposition binder or `Exists` applied to the predicate on T. Each body must be a proposition. |

A set and a predicate have different source roles even when their Lean
representations are definitionally equal. Reject application of a set as
a function, membership in a predicate and equality between the two. Use
equivalence to compare propositions. Reject higher-order arguments,
quantification over sets or functions, implicit set images and mixed
element types.

## Methods, aliases and checks

The [42 base arithmetic and order methods](../naming.md#method-catalog) are
normative, including each direction, side condition and domain restriction.
The preview extends this frozen list with three
[real inequality methods](derivations.md#real-inequality-steps).
The four methods for the natural embedding compare complete endpoints.
A named method fixes the final inference. Failure to discharge a premise
leaves the goal open. The catalog records one public theorem and one
rejection per method. For a rule with premises, remove its final premise.
For a premise-free rule, supply an inapplicable conclusion.

Accept `calc`, `case lt`, `case eq`, `case succ` and `by auto` in the same
positions as `calculation`, `case strict inequality`, `case equality`,
`case successor` and `by automatic reasoning`. Canonicalize `<=` to `≤`
and both `×` and `·` to `*` in arithmetic. Match whole tokens in context.
An entire method phrase takes precedence over a bare reference. Preserve
legacy applications such as `by rfl` and `by Eq.symm h` as explicit evidence.
Use a mathematical reading only when replay chooses exactly that application
and those premises. Otherwise use `by Lean` for a supported explicit term.

Run the public controls from the repository root.

```sh
python3 -m unittest -v tests.spec_catalog
python3 -m tests.spec_catalog --lean
```

The [tests](../../tests/spec_catalog.py) enumerate the 51 resolved
signatures, check invalid types and arities, and exercise both conversion
directions on the current method fragment against fixed Lean examples.
The second command asks Lean to compare elaborated operators with explicit
instance paths using syntactic equality and to check the method examples.
These are development controls. Independent fixture provenance, full
translation checks and dependency audits require separate evidence.
