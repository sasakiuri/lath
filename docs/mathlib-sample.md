# Public Mathlib calibration set

These ten declarations are public examples for developing the Lean importer. Exclude them and their variants from the blind problems in the [evaluation plan](evaluation.md). The proposed routes below are design hypotheses. No individual declaration has been scored. The file probe below measures a different unit.

The [manifest](../lake-manifest.json) pins Mathlib v4.19.0 at [`c44e0c8ee63ca166450922a373c7409c5d26b00b`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib). Paths below start in `Mathlib/`. Line ranges cover each declaration and proof. Resolve the name in its original module to retain section variables, universes, instances and imports.

At Lath `8e7b9c5`, the [import tests](../tests/test_import.py) exercise a restricted grammar over real and natural arithmetic with the fixed import `Mathlib.Data.Real.Basic`. These examples extend beyond that grammar. For instance, specializing a generic semigroup identity to real numbers changes its statement.

| Domain | Declaration and source lines | Mathematical statement | Proposed v1 route and evidence to inspect |
| --- | --- | --- | --- |
| Logic | `Function.mt` [Logic/Basic.lean 125](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Logic/Basic.lean#L125) | From `a → b` and `¬b`, infer `¬a`. | Natural. Recover modus tollens with both premises. |
| Logic | `congr_arg_heq` [Logic/Basic.lean 50–52](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Logic/Basic.lean#L50-L52) | A dependent function maps equal inputs to heterogeneously equal outputs. | Unsupported if the importer cannot preserve the dependent codomain and `HEq`. Diagnose both. |
| Set theory | `Set.mem_of_mem_of_subset` [Data/Set/Basic.lean 192–193](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Set/Basic.lean#L192-L193) | From `x ∈ s` and `s ⊆ t`, infer `x ∈ t`. | Natural. Apply the inclusion to the membership proof. |
| Set theory | `SetCoe.forall` [Data/Set/Basic.lean 148–149](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Set/Basic.lean#L148-L149) | Quantifying over a subtype is equivalent to quantifying over elements and their membership proofs. | Structured. Retain the predicate on the subtype and the pair `⟨x, h⟩`. |
| Number theory | `Nat.exists_dvd_of_not_prime2` [Data/Nat/Prime/Basic.lean 68–71](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Nat/Prime/Basic.lean#L68-L71) | A nonprime natural `n ≥ 2` has a divisor `m` with `2 ≤ m < n`. | Structured. Retain the witness `minFac n`, divisibility and both bounds. |
| Number theory | `Nat.Prime.eq_two_or_odd` [Data/Nat/Prime/Basic.lean 41–43](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Nat/Prime/Basic.lean#L41-L43) | A prime natural `p` satisfies `p = 2 ∨ p % 2 = 1`. | Fallback. Preserve the disjunction proof including the local decision procedure. |
| Algebra | `mul_left_comm` [Algebra/Group/Basic.lean 114–115](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Group/Basic.lean#L114-L115) | In a commutative semigroup, `a * (b * c) = b * (a * c)`. | Natural. Reconstruct the reassociation and exchange while retaining the instance. |
| Algebra | `inv_unique` [Algebra/Group/Basic.lean 202–203](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Group/Basic.lean#L202-L203) | In a commutative monoid, `x * y = 1` and `x * z = 1` imply `y = z`. | Structured. Preserve the use of commutativity to obtain a left inverse. |
| Analysis | `Real.continuous_exp` [Analysis/SpecialFunctions/Exp.lean 157–158](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/SpecialFunctions/Exp.lean#L157-L158) | The real exponential is continuous. | Structured. Preserve composition through the complex embedding, exponential and real part. |
| Analysis | `Real.tendsto_exp_atTop` [Analysis/SpecialFunctions/Exp.lean 213–217](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/SpecialFunctions/Exp.lean#L213-L217) | The real exponential tends to positive infinity as its argument tends to positive infinity. | Fallback. Keep both filters and the eventual lower bound used for comparison. |

For a future run, record the actual route for every row. **Natural** uses mathematical language. **Structured** exposes typed low-level steps. **Fallback** retains explicit Lean evidence for replay. **Unsupported** requires a diagnostic when no safe representation exists. Only count a conversion after rechecking both endpoints and comparing statements, proof evidence and axiom dependencies. Report natural rendering separately.

[Calculations.lath](milestones/Calculations.lath) gives independent
derivations of the two algebra statements. The [paired terms](milestones/Calculations.lean)
and [direct citations](../tests/formal/AlgebraCitations.lean) allow
separate comparisons of the proof steps and the polymorphic statements.
These examples alone do not measure the whole-file import route.

## Whole-file baseline

At `8e7b9c5` the unmodified Python importer parsed **0 of 5** complete files. In table order the first reported errors were at lines 548, 79, 38, 56 and 75. The initial notation scan encountered Lean uses of `·` outside the permitted calculation layout. This early rejection does not evaluate the ten individual declarations. No tactic or module code was executed. Reproduce with the [pinned dependencies](baseline/8e7b9c5.md).

```sh
python3 - <<'PY'
from pathlib import Path
from lath.model import ParseError
from lath.syntax import parse

root = Path(".lake/packages/mathlib/Mathlib")
for path in ("Logic/Basic", "Data/Set/Basic", "Data/Nat/Prime/Basic",
             "Algebra/Group/Basic", "Analysis/SpecialFunctions/Exp"):
    try:
        parse((root / (path + ".lean")).read_text(encoding="utf-8"), lean=True)
        print(path, "parsed")
    except ParseError as error:
        print(path, error.line, error.expected)
PY
```
