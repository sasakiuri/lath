import Mathlib.Data.Real.Basic

-- Weakening hbc allows equality throughout the chain.
example : ¬ (∀ a b c : ℝ, a ≤ b → b ≤ c → a < c) := by
  intro claim
  exact lt_irrefl (0 : ℝ) (claim 0 0 0 le_rfl le_rfl)

-- A single upper bound would have to be strictly larger than itself.
example : ¬ (∃ y : ℝ, ∀ x : ℝ, x < y) := by
  intro claim
  obtain ⟨y, hy⟩ := claim
  exact lt_irrefl y (hy y)
