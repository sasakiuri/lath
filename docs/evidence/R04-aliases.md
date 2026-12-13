# Multiplication by zero in explicit proofs

The [first replay](replays/6ee20043/R04.md) on
`6ee200437077b0c924560ec41546af9411de1ae7` exercised 26 manuscripts.
When deriving the 42 catalog examples, the first Lean check of the
multiplication by zero method reported an unknown identifier. Both
aliases below also failed through the explicit compiler on its own.
The proof attempt was rejected. Neither input received verification.

## Reproduce

Build the release example on that revision in the pinned environment.
Use the following two separate inputs with
`target/release/examples/explicit_probe`, supplied as a JSON array
of two manuscript strings on standard input.

```text
lemma zeroProduct
let x : ℝ
show x * 0 = 0
proof
by Lean mul_zero x
end
```

```text
lemma zeroProduct
let x : ℝ
show 0 * x = 0
proof
by Lean zero_mul x
end
```

Both failures were at line 5, column 9 of the first checked program.
The mapped reason span was [54, 69) in the respective source bytes.

| Generated proof line | Lean diagnostic |
| --- | --- |
| `exact _root_.mul_zero «x»` | `unknown identifier '_root_.mul_zero'` |
| `exact _root_.zero_mul «x»` | `unknown identifier '_root_.zero_mul'` |

Checking the 62 allowlisted application heads under root qualification
with the pinned Lean and Mathlib isolated the two exported projections.
The names resolve to `MulZeroClass.mul_zero` and
`MulZeroClass.zero_mul`. The emitter now uses those declarations
with absolute names. Unqualified local references still resolve by
binder identity. The source allowlist is unchanged.

The [public comparison](../../tests/qualification_explicit.py) retains
the previous 26 manuscripts and adds four cases covering both orders
over both natural numbers and reals. It compares the complete elaborated
proof and declaration evidence with the reference.
