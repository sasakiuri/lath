import Mathlib.Data.Real.Basic

theorem split_bound (a b c : ℝ) (hab : a ≤ b) (hbc : b < c) : a < c := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · calc
      a < b := hlt
      _ < c := hbc
  · calc
      a = b := heq
      _ < c := hbc
