import Coordinates.Vectors
import Fit.BestSlope

namespace Geometry

open Coordinates Sample Fit

noncomputable def residual (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) : Fin n → ℝ :=
  minus n y (scale n a x)

noncomputable def perpendicular (n : ℕ) (x y : Fin n → ℝ) : Prop :=
  dot n x y = 0

theorem lossLength (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    loss n x y a = lengthSquared n (residual n x y a) :=
  Eq.symm (dotSelf n (residual n x y a))

theorem dotResidual (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    dot n x (residual n x y a) = cross n x y - a * energy n x := by
  calc
    dot n x (residual n x y a) = dot n x y - dot n x (scale n a x) :=
      dotSubRight n x y (scale n a x)
    _ = dot n x y - a * dot n x x :=
      congrArg (fun v => dot n x y - v) (dotScaleRight n a x x)
    _ = cross n x y - a * energy n x :=
      congrArg (fun v => cross n x y - a * v) (dotSelf n x)

theorem normalIff (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    perpendicular n x (residual n x y a) ↔ a * energy n x = cross n x y :=
  Iff.intro
    (fun h => Eq.symm (Iff.mp sub_eq_zero (Eq.trans (Eq.symm (dotResidual n x y a)) h)))
    (fun h => Eq.trans (dotResidual n x y a) (Iff.mpr sub_eq_zero (Eq.symm h)))

theorem shift (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ) :
    residual n x y t = minus n (residual n x y a) (scale n (t - a) x) :=
  funext (fun i => Eq.trans
    (Eq.symm (sub_sub_sub_cancel_right (y i) (t * x i) (a * x i)))
    (congrArg (fun v => y i - a * x i - v) (Eq.symm (sub_mul t a (x i)))))

theorem orthogonalDifference (n : ℕ) (u v : Fin n → ℝ) (h : perpendicular n u v) :
    lengthSquared n (minus n u v) = lengthSquared n u + lengthSquared n v := by
  calc
    lengthSquared n (minus n u v) =
        dot n u (minus n u v) - dot n v (minus n u v) :=
      dotSubLeft n u v (minus n u v)
    _ = (dot n u u - dot n u v) - (dot n v u - dot n v v) :=
      congrArg₂ (fun b c => b - c) (dotSubRight n u u v) (dotSubRight n v u v)
    _ = (dot n u u - 0) - (0 - dot n v v) :=
      congrArg₂ (fun b c => (dot n u u - b) - (c - dot n v v)) h
        (Eq.trans (dotSymmetry n v u) h)
    _ = dot n u u - (0 - dot n v v) :=
      congrArg (fun b => b - (0 - dot n v v)) (sub_zero (dot n u u))
    _ = dot n u u + dot n v v - 0 := sub_sub_eq_add_sub (dot n u u) 0 (dot n v v)
    _ = lengthSquared n u + lengthSquared n v := sub_zero (dot n u u + dot n v v)

theorem lengthScale (n : ℕ) (x : Fin n → ℝ) (b : ℝ) :
    lengthSquared n (scale n b x) = energy n x * b ^ 2 := by
  calc
    lengthSquared n (scale n b x) = b * dot n x (scale n b x) :=
      dotScaleLeft n b x (scale n b x)
    _ = b * (b * dot n x x) := congrArg (fun v => b * v) (dotScaleRight n b x x)
    _ = b * b * dot n x x := Eq.symm (mul_assoc b b (dot n x x))
    _ = dot n x x * (b * b) := mul_comm (b * b) (dot n x x)
    _ = energy n x * b ^ 2 :=
      congrArg₂ (fun c d => c * d) (dotSelf n x) (Eq.symm (pow_two b))

theorem scaledPerpendicular (n : ℕ) (x r : Fin n → ℝ) (h : perpendicular n x r) (b : ℝ) :
    perpendicular n r (scale n b x) :=
  Eq.trans (dotSymmetry n r (scale n b x))
    (Eq.trans (dotScaleLeft n b x r)
      (Eq.trans (congrArg (fun v => b * v) h) (mul_zero b)))

theorem lossSum (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ)
    (h : perpendicular n x (residual n x y a)) :
    loss n x y t = loss n x y a + energy n x * (t - a) ^ 2 := by
  calc
    loss n x y t = lengthSquared n (residual n x y t) := lossLength n x y t
    _ = lengthSquared n (minus n (residual n x y a) (scale n (t - a) x)) :=
      congrArg (fun v => lengthSquared n v) (shift n x y t a)
    _ = lengthSquared n (residual n x y a) + lengthSquared n (scale n (t - a) x) :=
      orthogonalDifference n (residual n x y a) (scale n (t - a) x)
        (scaledPerpendicular n x (residual n x y a) h (t - a))
    _ = loss n x y a + energy n x * (t - a) ^ 2 :=
      congrArg₂ (fun b c => b + c) (Eq.symm (lossLength n x y a)) (lengthScale n x (t - a))

theorem geometricGap (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ)
    (h : perpendicular n x (residual n x y a)) :
    loss n x y t - loss n x y a = energy n x * (t - a) ^ 2 :=
  Iff.mpr sub_eq_iff_eq_add' (lossSum n x y t a h)

theorem optimalNormal (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) (ha : optimal n x y a) :
    a * energy n x = cross n x y := by
  rcases lt_or_eq_of_le (nonnegative n x) with hs | hz
  · exact Eq.trans (congrArg (fun v => v * energy n x) (onlySlope n x y hs a ha))
      (solveNormal n x y hs)
  · exact normalAtZero n x y (Eq.symm hz) a

theorem optimalIff (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    optimal n x y a ↔ perpendicular n x (residual n x y a) :=
  Iff.intro
    (fun ha => Iff.mpr (normalIff n x y a) (optimalNormal n x y a ha))
    (fun h => normalMinimum n x y a (Iff.mp (normalIff n x y a) h))

theorem zeroFit (n : ℕ) (x : Fin n → ℝ) (hs : energy n x = 0) (a : ℝ) :
    scale n a x = zeros n :=
  Eq.trans (congrArg (fun v => scale n a v) (funext (zeroEntry n x hs))) (scaleZero n a)

theorem uniqueFit (n : ℕ) (x y : Fin n → ℝ) (a b : ℝ)
    (ha : optimal n x y a) (hb : optimal n x y b) :
    scale n a x = scale n b x := by
  rcases lt_or_eq_of_le (nonnegative n x) with hs | hz
  · exact congrArg (fun v => scale n v x)
      (Eq.trans (onlySlope n x y hs a ha) (Eq.symm (onlySlope n x y hs b hb)))
  · exact Eq.trans (zeroFit n x (Eq.symm hz) a) (Eq.symm (zeroFit n x (Eq.symm hz) b))

theorem uniqueResidual (n : ℕ) (x y : Fin n → ℝ) (a b : ℝ)
    (ha : optimal n x y a) (hb : optimal n x y b) :
    residual n x y a = residual n x y b :=
  congrArg (fun v => minus n y v) (uniqueFit n x y a b ha hb)

theorem hasProjection (n : ℕ) (x y : Fin n → ℝ) :
    ∃ a : ℝ, perpendicular n x (residual n x y a) := by
  rcases lt_or_eq_of_le (nonnegative n x) with hs | hz
  · exact Exists.intro (cross n x y / energy n x)
      (Iff.mpr (normalIff n x y (cross n x y / energy n x)) (solveNormal n x y hs))
  · exact Exists.intro 0 (Iff.mpr (normalIff n x y 0) (normalAtZero n x y (Eq.symm hz) 0))

theorem positiveOfUnique (n : ℕ) (x y : Fin n → ℝ)
    (hu : ∀ a b : ℝ, optimal n x y a → optimal n x y b → a = b) : 0 < energy n x := by
  rcases lt_or_eq_of_le (nonnegative n x) with hs | hz
  · exact hs
  · exact False.elim (zero_ne_one (hu 0 1 (everySlope n x y (Eq.symm hz) 0)
      (everySlope n x y (Eq.symm hz) 1)))

theorem uniqueCoefficientIff (n : ℕ) (x y : Fin n → ℝ) :
    (∀ a b : ℝ, optimal n x y a → optimal n x y b → a = b) ↔ 0 < energy n x :=
  Iff.intro (positiveOfUnique n x y) (fun hs a b ha hb =>
    Eq.trans (onlySlope n x y hs a ha) (Eq.symm (onlySlope n x y hs b hb)))

end Geometry
