import Mathlib.Data.Real.Basic

-- The real identity is the oneRow lemma of LeastSquares.lean.
-- Here the same argument can also be checked over the rationals.
theorem oneRow (x y t a : ℝ) :
    (y - t * x) ^ 2 - (y - a * x) ^ 2 =
      (t - a) * ((t + a) * x ^ 2 - 2 * (x * y)) := by
  rw [sq_sub_sq, sub_sub_sub_cancel_left, ← sub_mul, ← add_sub_add_comm,
    ← two_mul, ← add_mul, ← neg_sub t a, neg_mul, mul_neg, ← neg_mul, neg_sub,
    mul_left_comm, sub_mul ((t + a) * x), mul_assoc (t + a), ← sq,
    mul_assoc 2, mul_comm y x]

theorem rationalRow (x y t a : ℚ) :
    (y - t * x) ^ (2 : ℕ) - (y - a * x) ^ (2 : ℕ) =
      (t - a) * ((t + a) * x ^ (2 : ℕ) - 2 * (x * y)) := by
  rw [sq_sub_sq, sub_sub_sub_cancel_left, ← sub_mul, ← add_sub_add_comm,
    ← two_mul, ← add_mul, ← neg_sub t a, neg_mul, mul_neg, ← neg_mul, neg_sub,
    mul_left_comm, sub_mul ((t + a) * x), mul_assoc (t + a), ← sq,
    mul_assoc 2, mul_comm y x]
