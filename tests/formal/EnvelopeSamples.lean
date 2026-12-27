-- Evaluate the generated theorem on both sides of the split and at the overlap.
example : ((0 : ℝ) + max 0 (0 - 2)) / 2 = 0 := by
  rw [OAI.ExactModuli.half_envelope, zero_div, zero_sub, max_eq_left (neg_nonpos.mpr zero_le_one)]

example : ((2 : ℝ) + max 0 (2 - 2)) / 2 = 1 := by
  have h : (2 : ℝ) - 1 = 1 := sub_eq_iff_eq_add.mpr one_add_one_eq_two.symm
  rw [OAI.ExactModuli.half_envelope, div_self two_ne_zero, h, max_self]

example : ((2 + 2 : ℝ) + max 0 (2 + 2 - 2)) / 2 = 2 + 2 - 1 := by
  have h : (2 : ℝ) ≤ 2 + 2 - 1 := le_sub_iff_add_le.mpr (add_le_add le_rfl one_le_two)
  rw [OAI.ExactModuli.half_envelope, add_self_div_two, max_eq_right h]
