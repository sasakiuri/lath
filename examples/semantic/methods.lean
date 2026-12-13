import Mathlib.Data.Real.Basic

noncomputable def nextValue (x : ℝ) : ℝ := x + 1

theorem next_below_limit (x y total bound limit : ℝ) (sameInput : x = y) (totalValue : total = y + 1) (upperBound : total ≤ bound) (margin : bound < limit) : nextValue x < limit := by
  calc
    nextValue x = x + 1 := rfl
    _ = y + 1 := congr (congrArg Add.add sameInput) rfl
    _ = total := Eq.symm totalValue
    _ < limit := lt_of_le_of_lt upperBound margin
