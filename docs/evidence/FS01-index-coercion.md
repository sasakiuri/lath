# Finite index conversion · 2026-12-30 UTC

At `3807ec419d6c4d818c20d298d5952b2d8281c500` the following
input to `target/release/lath-preview library-proof` was pending with
an empty diagnostics array.

```lath
module Example.Indices
import Mathlib.Algebra.BigOperators.Fin
namespace Example

define total
  let y : Fin(1) → ℕ
  type ℕ
  value ∑ i < 2, y(i)
end
```

On the pinned Lean 4.19 project, appending the following to the
emission and running `lean --stdin` succeeded.

```lean
#print Example.total
example : Example.total ![7] = 14 := by decide
```

Lean printed the following definition.

```lean
def Example.total : (Fin 1 → ℕ) → ℕ :=
fun y => ∑ i, y ↑↑i
```

Both positions used the only available element. A natural variable
had the same problem. Adding `let k : ℕ` and changing the body to
`value y(k)` gave `fun y k => y ↑k`. Lean accepted
`example : Example.total ![7] 200 = 7 := by decide`. Finally
`y : Fin(n + 1) → ℕ` and `∑ i < n, y(i)` inserted the same two
coercions as the first example.

Literal subscripts and the indexed examples in the first [FS01
run](FS01.md) passed their original tests. Those tests missed direct
applications to an index with a different bound or a natural variable.
Repeat the finite family, induction, square and fit checks after fixing
this omission. Preserve an explicit embedding such as
`Fin.castSucc` when passing to a larger domain.
