import Mathlib.Data.Real.Basic

noncomputable def bump (x : ℝ) : ℝ := x + 1

theorem bump_larger (x : ℝ) : x < bump x := by
  calc
    x < x + 1 := lt_add_one x
    _ = bump x := rfl
