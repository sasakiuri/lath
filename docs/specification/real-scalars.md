# Real scalar extension, version 1

The Rust preview accepts the two public manuscripts
[SquareBound](../milestones/SquareBound.lath) and
[HalfEnvelope](../milestones/HalfEnvelope.lath) under the existing
`Mathlib.Data.Real.Basic` import. Run `lath-preview verify FILE --json` to check
a manuscript or `lath-preview roundtrip FILE --json` to check a reconstruction.

## Names, parameters and expressions

Each component of a qualified claim name uses the ordinary name grammar.
For example, `Analysis.bound` denotes two Lean name components. Quoting the
whole string as a single name changes its identity. A claim name grants no
access to a library or to the claim during its proof.

`implicit a, b ∈ ℝ` introduces two ordered implicit parameters. The domain
can also be ℕ. Accept `:` in place of `∈`. Ordinary `let` parameters and
`assume` premises stay explicit. Lean infers implicit arguments at use sites.
The checked declaration preserves their visibility even when the proof is
unchanged. Both independent statement carriers use `fun h => @h` to suppress
Lean's automatic introduction of implicit lambdas in an identity proof.

| Expression | Operands and result | Reading |
| --- | --- | --- |
| `\|x\|` | ℝ → ℝ | Absolute value of the enclosed term |
| `max(x, y)` | ℝ × ℝ → ℝ | Maximum. Also accept `max` followed by two atoms, as in `max 0 (t - 2)`. |
| `x - y` | ℝ × ℝ → ℝ | Subtraction, left associative at the precedence of addition |
| `x / y` | ℝ × ℝ → ℝ | Lean's real division, left associative at the precedence of multiplication |

No operand receives an implicit natural-to-real cast. Division uses Lean's
total operation. A cancellation proof still needs a nonzero denominator.

## Cancelling a real denominator

```lath
lemma cancelFactor
  let T, S ∈ ℝ
  assume h : S ≠ 0
  show (T / S) * S = T
proof
  by cancelling denominator h
end
```

Both occurrences of `S` and the surviving `T` must match, including the
identities of bound variables. The rule uses `div_mul_cancel₀`. With
`h : 0 < S`, use `by cancelling positive denominator h` to supply
`ne_of_gt h`. A lower bound `0 ≤ S` includes zero and cannot justify
this step. Omitting the premise leaves `S ≠ 0` in the obligation's
`required` field with diagnostic `proof.nonzero_required`.

At zero, `T / 0 = 0` and `(T / 0) * 0 = 0` hold even when `T ≠ 0`.
See the paired [Lath](../milestones/RealDivision.lath) and
[Lean](../milestones/RealDivision.lean) proofs and the
[exact rational embedding](rationals.md#embedding-into-the-reals).

## Evidence in facts and calculation links

Letters in this table denote real terms. Each name following a reason must
refer to available evidence for the displayed premise. Parentheses,
annotations and binder identity are checked before emission.

| Reason | Required evidence | Goal |
| --- | --- | --- |
| `absolute value bound` | None | `x ≤ \|x\|` |
| `comparison of squares h hb` | `h : x ^ 2 ≤ y ^ 2`, then `hb : 0 ≤ y` | `\|x\| ≤ y` |
| `totality of order` | None | `x ≤ y ∨ y ≤ x` |
| `nonpositive difference h` | `x ≤ y` | `x - y ≤ 0` |
| `nonnegative difference h` | `y ≤ x` | `0 ≤ x - y` |
| `left maximum h` | `y ≤ x` | `max(x, y) = x` |
| `right maximum h` | `x ≤ y` | `max(x, y) = y` |
| `adding on the left h` | `x ≤ y` | `z + x ≤ z + y` |
| `halving both sides h` | `x ≤ y` | `x / 2 ≤ y / 2` |
| `regrouping a difference` | None | `x + (y - z) = x + y - z` |
| `cancelling denominator h` | `y ≠ 0` | `(x / y) * y = x` |
| `cancelling positive denominator h` | `0 < y` | `(x / y) * y = x` |
| `division by zero` | None | `x / 0 = 0` |
| `zero factor` | None | `x * 0 = 0` |
| `division of a difference` | None | `(x - y) / z = x / z - y / z` |
| `halving a double` | None | `(x + x) / 2 = x` |
| `two divided by two` | Nonzero two from the library | `(2 : ℝ) / 2 = 1` |
| `reversing equality h` | `x = y` | `y = x` |
| `substitution h` | `x = y` | Replace occurrences of `x` by `y` in an arithmetic expression on the left to obtain the right side. |

The equality rule `reversing equality h` also applies to other supported
types. Its single operand must prove the reversed equality at those exact
types. It uses no cast or search. See the [named premise
examples](readings.md#choosing-a-premise).

The [closed rule table](../../crates/lath/src/mir/scalar.rs) fixes the
library heads and proof arguments. It cannot accept an arbitrary tactic.
For `substitution h` the two sides must differ. The reader permits one forward
rewrite in a calculation link or a local fact, with no extra targets or
modifiers. A failed rewrite, a swapped premise or a missing branch prevents
verification. A successful reconstruction must replay the full checked
proof, including implicit arguments, instances and references to local facts.
For a selected occurrence or the reverse direction see
[directed equality](directed-equality.md).

## Representation and compatibility

[Grammar version 1](grammar.toml) and [MIR version 2](mir.md) retain their
existing vocabulary. Graphs using this extension include
`"extensions": {"realScalars": 1}` at the root. A parameter can carry
`"implicit": true`. The new expression operators are `abs`, `max`, `-` and
`/`. A `scalar` reason has ordered `uses` edges to the written references.
Qualified claims keep the full name in one declaration record. Old graphs
omit the extension field. A consumer without support for the declared
version must reject the graph. Source remains the authority for replay.
