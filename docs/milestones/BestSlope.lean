import Fit.LossChange

namespace Fit

open Sample

noncomputable def optimal (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) : Prop :=
  ∀ t : ℝ, loss n x y a ≤ loss n x y t

theorem normalMinimum (n : ℕ) (x y : Fin n → ℝ) (a : ℝ)
    (h : a * energy n x = cross n x y) : optimal n x y a :=
  fun t => Iff.mp sub_nonneg
    (le_of_le_of_eq (mul_nonneg (nonnegative n x) (sq_nonneg (t - a)))
      (Eq.symm (gap n x y t a h)))

theorem solveNormal (n : ℕ) (x y : Fin n → ℝ) (hs : 0 < energy n x) :
    cross n x y / energy n x * energy n x = cross n x y :=
  div_mul_cancel₀ (cross n x y) (ne_of_gt hs)

theorem bestSlope (n : ℕ) (x y : Fin n → ℝ) (hs : 0 < energy n x) :
    optimal n x y (cross n x y / energy n x) :=
  normalMinimum n x y (cross n x y / energy n x) (solveNormal n x y hs)

theorem uniqueBestSlope (n : ℕ) (x y : Fin n → ℝ) (hs : 0 < energy n x)
    (t : ℝ) (ht : t ≠ cross n x y / energy n x) :
    loss n x y (cross n x y / energy n x) < loss n x y t :=
  Iff.mp sub_pos
    (lt_of_lt_of_eq (mul_pos hs (sq_pos_of_ne_zero (Iff.mpr sub_ne_zero ht)))
      (Eq.symm (gap n x y t (cross n x y / energy n x) (solveNormal n x y hs))))

theorem onlySlope (n : ℕ) (x y : Fin n → ℝ) (hs : 0 < energy n x)
    (t : ℝ) (ht : optimal n x y t) : t = cross n x y / energy n x :=
  Classical.byContradiction (fun h =>
    not_le_of_gt (uniqueBestSlope n x y hs t h) (ht (cross n x y / energy n x)))

theorem crossZero (n : ℕ) (x y : Fin n → ℝ) (hs : energy n x = 0) :
    cross n x y = 0 :=
  Finset.sum_eq_zero (fun i _ => Eq.trans
    (congrArg (fun v => v * y i) (zeroEntry n x hs i)) (zero_mul (y i)))

theorem normalAtZero (n : ℕ) (x y : Fin n → ℝ) (hs : energy n x = 0) (a : ℝ) :
    a * energy n x = cross n x y := by
  calc
    a * energy n x = a * 0 := congrArg (fun v => a * v) hs
    _ = 0 := mul_zero a
    _ = cross n x y := Eq.symm (crossZero n x y hs)

theorem flatLoss (n : ℕ) (x y : Fin n → ℝ) (hs : energy n x = 0) (t a : ℝ) :
    loss n x y t = loss n x y a :=
  Iff.mp sub_eq_zero
    (Eq.trans (gap n x y t a (normalAtZero n x y hs a))
      (Eq.trans (congrArg (fun v => v * (t - a) ^ 2) hs) (zero_mul ((t - a) ^ 2))))

theorem everySlope (n : ℕ) (x y : Fin n → ℝ) (hs : energy n x = 0) (a : ℝ) :
    optimal n x y a :=
  fun t => le_of_eq (flatLoss n x y hs a t)

theorem alternatives (n : ℕ) (x y : Fin n → ℝ) :
    (0 < energy n x ∧ optimal n x y (cross n x y / energy n x) ∧
      (∀ t : ℝ, optimal n x y t → t = cross n x y / energy n x)) ∨
    (energy n x = 0 ∧ (∀ a : ℝ, optimal n x y a)) := by
  rcases lt_or_eq_of_le (nonnegative n x) with hs | hz
  · exact Or.inl (And.intro hs (And.intro (bestSlope n x y hs) (onlySlope n x y hs)))
  · exact Or.inr (And.intro (Eq.symm hz) (everySlope n x y (Eq.symm hz)))

-- An exact minimum value without any reciprocal. This remains valid at S = 0.
theorem originGap (S a : ℝ) : S * (0 - a) ^ 2 = (a * S) * a := by
  calc
    S * (0 - a) ^ 2 = S * (a - 0) ^ 2 := congrArg (fun v => S * v) (sub_sq_comm 0 a)
    _ = S * a ^ 2 := congrArg (fun v => S * v ^ 2) (sub_zero a)
    _ = S * (a * a) := congrArg (fun v => S * v) (sq a)
    _ = S * a * a := Eq.symm (mul_assoc S a a)
    _ = a * S * a := congrArg (fun v => v * a) (mul_comm S a)

theorem fittedValue (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) (h : a * energy n x = cross n x y) :
    loss n x y a = loss n x y 0 - cross n x y * a := by
  calc
    loss n x y a = loss n x y 0 - (loss n x y 0 - loss n x y a) :=
      Eq.symm (sub_sub_cancel (loss n x y 0) (loss n x y a))
    _ = loss n x y 0 - energy n x * (0 - a) ^ 2 :=
      congrArg (fun v => loss n x y 0 - v) (gap n x y 0 a h)
    _ = loss n x y 0 - (a * energy n x) * a :=
      congrArg (fun v => loss n x y 0 - v) (originGap (energy n x) a)
    _ = loss n x y 0 - cross n x y * a := congrArg (fun v => loss n x y 0 - v * a) h

theorem scaledValue (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) (h : a * energy n x = cross n x y) :
    loss n x y a * energy n x = loss n x y 0 * energy n x - cross n x y * cross n x y := by
  calc
    loss n x y a * energy n x = (loss n x y 0 - cross n x y * a) * energy n x :=
      congrArg (fun v => v * energy n x) (fittedValue n x y a h)
    _ = loss n x y 0 * energy n x - (cross n x y * a) * energy n x :=
      sub_mul (loss n x y 0) (cross n x y * a) (energy n x)
    _ = loss n x y 0 * energy n x - cross n x y * (a * energy n x) :=
      congrArg (fun v => loss n x y 0 * energy n x - v) (mul_assoc (cross n x y) a (energy n x))
    _ = loss n x y 0 * energy n x - cross n x y * cross n x y :=
      congrArg (fun v => loss n x y 0 * energy n x - cross n x y * v) h

end Fit
