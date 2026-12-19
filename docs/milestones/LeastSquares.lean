import Mathlib.Data.Real.Basic

/- A public reference for the v0.22 demonstration. The list preserves
   repeated observations. This file runs directly in Lean. -/

namespace LathRoadmap

def total (f : ℝ → ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (x, y) :: rows => f x y + total f rows

def energy := total fun x _ => x ^ 2
def cross := total fun x y => x * y
def loss (rows : List (ℝ × ℝ)) (t : ℝ) :=
  total (fun x y => (y - t * x) ^ 2) rows

private theorem oneRow (x y t a : ℝ) :
    (y - t * x) ^ 2 - (y - a * x) ^ 2 =
      (t - a) * ((t + a) * x ^ 2 - 2 * (x * y)) := by
  rw [sq_sub_sq, sub_sub_sub_cancel_left, ← sub_mul, ← add_sub_add_comm,
    ← two_mul, ← add_mul, ← neg_sub t a, neg_mul, mul_neg, ← neg_mul, neg_sub,
    mul_left_comm, sub_mul ((t + a) * x), mul_assoc (t + a), ← sq,
    mul_assoc 2, mul_comm y x]

theorem difference (rows : List (ℝ × ℝ)) (t a : ℝ) :
    loss rows t - loss rows a =
      (t - a) * ((t + a) * energy rows - 2 * cross rows) := by
  unfold loss energy cross
  induction rows with
  | nil => simp [total]
  | cons p rows ih =>
    obtain ⟨x, y⟩ := p
    simp only [total]
    rw [add_sub_add_comm, oneRow, ih, mul_add (t + a), mul_add 2,
      add_sub_add_comm, mul_add (t - a)]

theorem gap (rows : List (ℝ × ℝ)) (t a : ℝ) (ha : a * energy rows = cross rows) :
    loss rows t - loss rows a = energy rows * (t - a) ^ 2 := by
  rw [difference, add_mul, ← ha, two_mul, add_sub_add_comm, sub_self, add_zero,
    ← sub_mul, sq]
  ac_rfl

theorem uniqueBestSlope (rows : List (ℝ × ℝ)) (hs : 0 < energy rows)
    (t : ℝ) (ht : t ≠ cross rows / energy rows) :
    loss rows (cross rows / energy rows) < loss rows t := by
  apply sub_pos.mp
  rw [gap rows t _ (div_mul_cancel₀ (cross rows) hs.ne')]
  exact mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))

theorem energyNonnegative (rows : List (ℝ × ℝ)) : 0 ≤ energy rows := by
  unfold energy
  induction rows with
  | nil => exact le_rfl
  | cons p rows ih =>
    obtain ⟨x, y⟩ := p
    exact add_nonneg (sq_nonneg x) ih

theorem flatLoss (rows : List (ℝ × ℝ)) (hs : energy rows = 0) (t a : ℝ) :
    loss rows t = loss rows a := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    obtain ⟨x, y⟩ := p
    change x ^ 2 + energy rows = 0 at hs
    have hx : x ^ 2 = 0 :=
      le_antisymm ((le_add_of_nonneg_right (energyNonnegative rows)).trans_eq hs)
        (sq_nonneg x)
    rw [hx, zero_add] at hs
    change (y - t * x) ^ 2 + loss rows t = (y - a * x) ^ 2 + loss rows a
    simp [sq_eq_zero_iff.mp hx, ih hs]

end LathRoadmap
