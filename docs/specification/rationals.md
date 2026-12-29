# Rational scalars, version 1

Use the [Lath examples](../milestones/Rationals.lath) and the
[corresponding Lean proofs](../milestones/Rationals.lean) under the
pinned `Mathlib.Data.Real.Basic` import. The following proof keeps the
written denominators.

```lath
lemma thirdAndSixth
  show (1 : ℚ) / 3 + 1 / 6 = 1 / 2
proof
  by common denominators
end
```

## Embedding into the reals

Write `(↑x : ℝ)` for a rational `x`. The operand must determine ℚ
uniquely. For a fraction, write `(↑((2 : ℚ) / 4) : ℝ)` to divide in ℚ
before applying `Rat.cast`. A bare numeral in `(↑2 : ℝ)` keeps its
natural type. The typed graph distinguishes the signatures
`["↑","ℚ","ℝ"]` and `["↑","ℕ","ℝ"]`.

Given `h : x = y` over ℚ, the reason `casting equality h` proves
`(↑x : ℝ) = (↑y : ℝ)` by `congrArg Rat.cast h`. The operands retain
their order and identity. In [castFraction](../milestones/RealDivision.lath)
the rational proof uses the written numerators and denominators before
casting. Both [hover and step inspection](lsp.md) show the conversion.

## Types and fractions

A rational annotation or a rational operand selects ℚ. An explicit
`(↑z : ℚ)` requires an integer operand and elaborates to `Int.cast`
with `Rat.instIntCast`. For a natural `n`, write `(↑(↑n : ℤ) : ℚ)`.
An annotation never casts a variable. The scalar relation `x ≠ y`
uses Lean's `Ne` and requires matching operand types.

In a closed numeric comparison, an explicit type or uniquely typed
operand has priority. Otherwise use the sole compatible scalar domain
in scope when it is unique among the binders. When exactly one old
interpretation competes with ℚ, preserve that interpretation. Thus in
an empty context a bare negative numeral selects ℤ and division of
unsigned numerals selects ℝ. Use `(1 : ℚ) / 3` to request a rational
fraction. The proof method cannot choose a different statement.

A division whose two operands are signed numeral literals in ℚ, possibly
parenthesized or annotated, is a fraction literal. The expression graph
keeps both arguments and their original spans. Its `fraction` record
contains `written`, a pair of signed decimal strings, and `value`, their
reduced numerator and positive denominator as decimal strings. For
`(3 : ℚ) / (-6)` the pairs are `["3", "-6"]` and `["-1", "2"]`.
The paper prints the written fraction and its domain. No floating-point
conversion occurs.

A zero literal denominator gives `fraction.zero_denominator`. Both
literal magnitudes must be at most 2¹²⁷ − 1. Otherwise return
`fraction.range`. Invalid records carry `error` in place of `value`.
Ordinary division with a variable follows Lean's total division. For
example `x / 0 = x / 0` is reflexive. The preview never assumes that an
arbitrary denominator is nonzero.

The graph carries `extensions.rationalScalars = 1` for a rational type,
a cast to ℚ, disequality or a rational rule. The signatures include
`↑ℚ` from ℤ, unary `neg` and binary `/` at ℚ. An integer operand
also requires the [integer extension](integers.md).

## Evidence

| Reason | Admitted claim and evidence |
| --- | --- |
| `common denominators` | A sum of two rational fraction literals equals a third. Compute the two cross products and a common denominator. |
| `cross multiplication` | Two rational fraction literals have equal cross products. |
| `cancellation h` | For `x / x = 1`, cite an available `h : x ≠ 0` about exactly this denominator, in that direction. |

The first two rules compare reduced integer pairs locally. Overflow in
a checked intermediate leaves the proof incomplete. The emitted proof
uses `Rat.divInt_eq_div`, `Rat.divInt_add_divInt` for the sum, and
`Rat.divInt_eq_iff` for the final equality. Each nonzero integer premise
is proved by `of_decide_eq_true rfl`. The importer recognizes only the
two complete proof patterns. It never runs user-supplied decision code.
Both endpoints must reproduce the same proof applications and instances.

```lath
lemma cancel
  let x ∈ ℚ
  assume h : x ≠ 0
  show x / x = 1
proof
  by cancellation h
end
```

This last step elaborates to `div_self h`. Omitting the reference with
`by cancellation` leaves an open `proof.nonzero_required` diagnostic
with the typed premise in `expected` and the obligation's `required`
field. An unrelated or reversed premise fails. An open step supplies no
evidence for a later claim.
