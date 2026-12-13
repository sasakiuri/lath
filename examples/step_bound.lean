import Mathlib.Data.Real.Basic

theorem step_bound : ∀ n : ℕ, n ≤ n + 1 := by
  intro n
  induction n with
  | zero =>
    calc
      0 ≤ 0 + 1 := Nat.zero_le _
  | succ k ih =>
    calc
      k + 1 ≤ k + 1 + 1 := Nat.succ_le_succ ih
