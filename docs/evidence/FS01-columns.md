# FS01 · A column literal can wrap independently of the row

On `27586e805dfca7fc4884afac8a8649459cedb2e2`
both Lath readers accepted [this two-dimensional input](../../tests/formal/WrappedColumn.lath).
The row position has type `Fin(2)`. The second argument is the
literal 3, outside the allowed column positions 0, 1 and 2.

```lath
module Rectangular.OutOfBounds
import Mathlib.Data.Fin.Basic
namespace Rectangular

define wrongColumn
  let A : Fin(2) → Fin(3) → ℕ
  let i : Fin(2)
  type ℕ
  value A(i, 3)
end
```

The input SHA-256 is
`76e56a371e721ea3249f3b9143f7351f117c6886cc3e3e86292d9118d9efdc82`.
The emitted program has SHA-256
`e000483b95610f973897d2d6a24b2a650bc99f5d375a9d382e8465af06d4fae4`.
Here are the unchanged program and the two added controls.

```lean
import «Mathlib».«Data».«Fin».«Basic»
set_option autoImplicit false
namespace «Rectangular»
attribute [-instance] _root_.Fin.instNatCast
def «wrongColumn» («A» : ((_root_.Fin 2) → ((_root_.Fin 3) → ℕ))) («i» : (_root_.Fin 2)) : ℕ := («A» «i» 3)
end «Rectangular»
example (A : Fin 2 → Fin 3 → ℕ) (i : Fin 2) :
    Rectangular.wrongColumn A i = A i 0 := rfl
example : Rectangular.wrongColumn (fun _ j => 7 + j.val) 0 = 7 := rfl
```

Lean 4.19 accepted both proofs with warnings treated as errors.
The scoped guard against coercing a natural variable to `Fin` was
present. Numeral elaboration uses `OfNat` and takes a remainder.
The first example proves that the requested position always reads
column zero. The second exhibits the value 7 on the row $(7,8,9)$.

The original checks covered the leading domain. Check each successive
finite domain, including a family returned by applying a local
definition, then recheck the dependent finite sums, fits and vectors.
Keep the original reports at their tested revisions.
