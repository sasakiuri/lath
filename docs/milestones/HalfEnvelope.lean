import Mathlib.Data.Real.Basic

-- Local reference for the scalar lemma used in Daugavet/UpperBounds.
-- Distribute the maximum to give an independent check of the case split.
namespace OAI.ExactModuli

lemma half_envelope (t : ℝ) : (t + max 0 (t - 2)) / 2 = max (t / 2) (t - 1) := by
  have h : t + (t - 2) = 2 * (t - 1) := by
    rw [mul_sub, mul_one, two_mul, add_sub_assoc]
  rw [add_max, add_zero, h, ← max_div_div_right (show (0 : ℝ) ≤ 2 from zero_le_two),
    mul_div_cancel_left₀ _ two_ne_zero]

end OAI.ExactModuli

-- Keeping only the second branch would give the wrong value at zero.
example : ¬ (∀ t : ℝ, (t + max 0 (t - 2)) / 2 = t - 1) := by
  intro h
  have bad := h 0
  rw [zero_sub, max_eq_left (neg_nonpos.mpr zero_le_two), add_zero, zero_div, zero_sub] at bad
  exact (ne_of_gt (neg_lt_zero.mpr zero_lt_one)) bad
