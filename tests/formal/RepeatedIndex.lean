import Mathlib.Algebra.BigOperators.Fin

namespace RepeatedIndex

noncomputable def xs : Fin 3 → ℕ := ![1, 2, 1]
noncomputable def ys : Fin 3 → ℕ := ![2, 1, 2]

-- Replace the last index in the reversal [2, 1, 0] by 2. This picks
-- the same observed pair at both ends without visiting position zero.
noncomputable def repeatEnd : Fin 3 → Fin 3 :=
  ![Fin.last 2, Fin.castSucc (Fin.last 1), Fin.last 2]

theorem missingBijection : ¬ Function.Bijective repeatEnd := by
  intro h
  have same : (0 : Fin 3) = 2 := h.1 (show repeatEnd 0 = repeatEnd 2 from rfl)
  exact (by decide : (0 : Fin 3) ≠ 2) same

theorem sameEnergy : (∑ i, xs (repeatEnd i) * xs (repeatEnd i)) = 6 :=
  Fin.sum_univ_three fun i => xs (repeatEnd i) * xs (repeatEnd i)

theorem sameCross : (∑ i, xs (repeatEnd i) * ys (repeatEnd i)) = 6 :=
  Fin.sum_univ_three fun i => xs (repeatEnd i) * ys (repeatEnd i)

end RepeatedIndex
