# Integer scalars, version 1

The Rust preview reads [Integers.lath](../milestones/Integers.lath)
and [Integers.lean](../milestones/Integers.lean) under the pinned
`Mathlib.Data.Real.Basic` import. Both manuscripts use the same six
statements. Run `lath-preview roundtrip FILE --json` on either one.
Use `lath-preview doc FILE --json` on the Lath file to see the formulas.

## Resolving a difference

| Written expression | Result | Selected Lean structure |
| --- | --- | --- |
| `(2 : ℕ) - 5` | `0` in ℕ | `HSub.hSub` with `instSubNat` |
| `(2 : ℤ) - 5` | `-3` in ℤ | `HSub.hSub` with `Int.instSub` |
| `-((2 : ℤ) - 5)` | `3` in ℤ | `Neg.neg` with `Int.instNegInt` |
| `(↑(2 : ℕ) : ℤ) - 5` | `-3` in ℤ | `Nat.cast` with `instNatCastInt`, then integer subtraction |
| `(↑((2 : ℕ) - 5) : ℤ)` | `0` in ℤ | Natural subtraction, then `Nat.cast` with `instNatCastInt` |

Natural subtraction truncates at zero. Subtraction associates to the left
at the precedence of addition. Unary minus requires an integer operand.
It binds more tightly than multiplication and more loosely than squaring.
Thus `-(2 : ℤ) ^ 2` is `-4` and `(-(2 : ℤ)) ^ 2` is `4`.
Use parentheses between two minus signs to avoid starting a line comment.

An annotation constrains an expression. Only the arrow in `(↑n : ℤ)`
embeds a natural value in ℤ. Given `n ∈ ℕ` and `z ∈ ℤ`, reject
`n - z`, `-n`, `(n : ℤ)` and `(↑z : ℤ)`. The mismatch diagnostic for
`n - z` includes the ordered operand types. With no scalar binders,
`2 - 5 = 0` is ambiguous. Write the intended domain. A negative literal
in `2 - 5 = -3` selects ℤ in an empty context. The [rational extension](rationals.md)
preserves this reading.

## Typed expressions and display

The [preview signatures](../../tools/spec_catalog.py) include ℤ as a
scalar domain for binders, sets, functions, arithmetic, equality and order.
The graph marks `extensions.integerScalars = 1` for integer types, unary
minus, casts to ℤ and natural subtraction. Preserve binary `-` with both
operand types, unary `neg` and the separate `↑ℤ` edge from ℕ. The existing
`↑` operation still targets ℝ. Keep numerals unsigned in the graph and
apply negation explicitly. A renderer checks each signature and prints
the domain of natural and integer differences, negations and casts,
even if the source inferred it. The Lean printer can omit type annotations
in its display string. Compare the typed expressions and instance arguments
of each checked declaration, including its proof.

## Closed equalities

`by reflexivity` first compares the typed endpoints up to renaming bound
variables. For equality over ℕ and ℤ it can also compare closed expressions
built from literals, addition, subtraction, multiplication, squares, integer
negation and the written embedding. Local evaluation uses checked signed
128-bit integers. It stops on overflow, an unknown value, nesting at depth
96 or exhaustion of 4,096 node visits across both endpoints. It never
assigns values to free variables. Failure identifies the domain. The
ordinary proof path still has to validate the original expression with
Lean's `rfl`, check statement correspondence and apply the axiom policy.
