import Mathlib.Data.Real.Basic

-- Local Lean reference for the first complete lemma targeted in Minimal/Slots.lean.
-- This file uses Lath's Lean pin. It does not import the upstream project.
namespace IspMinimal

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  calc
    a ≤ |a| := le_abs_self a
    _ ≤ b := abs_le_of_sq_le_sq h hb

end IspMinimal

-- Dropping the sign condition admits a = 1 and b = -1.
example : ¬ (∀ a b : ℝ, a ^ 2 ≤ b ^ 2 → a ≤ b) := by
  intro h
  have impossible : (1 : ℝ) ≤ -1 := h 1 (-1) (by simp)
  exact (not_le_of_gt (lt_trans neg_one_lt_zero zero_lt_one)) impossible
