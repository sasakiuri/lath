import Mathlib.Data.Real.Basic

theorem strict_bound (a b c : ℝ) (hab : a ≤ b) (hbc : b < c) : a < c := by
  calc
    a ≤ b := hab
    _ < c := hbc
