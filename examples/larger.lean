import Mathlib.Data.Real.Basic

theorem larger : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  refine ⟨x + 1, ?_⟩
  calc
    x < x + 1 := lt_add_one x
