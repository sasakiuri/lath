import Polynomials
import Sample.Squares

/- An independent calculation on indexed observations. The list comparison
   in IndexedRows.lean uses the recursive definition from LeastSquares.lean. -/
namespace Fit

open Sample

noncomputable def cross (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

noncomputable def loss (n : ℕ) (x y : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (y i - t * x i) ^ 2

theorem rowDifference (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ) (i : Fin n) :
    (y i - t * x i) ^ 2 - (y i - a * x i) ^ 2 =
      (t - a) * ((t + a) * x i ^ 2 - 2 * (x i * y i)) :=
  oneRow (x i) (y i) t a

theorem collect (n : ℕ) (x y : Fin n → ℝ) (u v : ℝ) :
    (∑ i, (u * x i ^ 2 - v * (x i * y i))) = u * energy n x - v * cross n x y := by
  calc
    (∑ i, (u * x i ^ 2 - v * (x i * y i))) =
        (∑ i, u * x i ^ 2) - (∑ i, v * (x i * y i)) := Finset.sum_sub_distrib
    _ = u * energy n x - v * cross n x y :=
      congrArg₂ (fun p q => p - q) (Eq.symm (Finset.mul_sum Finset.univ (fun i => x i ^ 2) u))
        (Eq.symm (Finset.mul_sum Finset.univ (fun i => x i * y i) v))

theorem difference (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ) :
    loss n x y t - loss n x y a =
      (t - a) * ((t + a) * energy n x - 2 * cross n x y) := by
  calc
    loss n x y t - loss n x y a =
        ∑ i, ((y i - t * x i) ^ 2 - (y i - a * x i) ^ 2) :=
      Eq.symm Finset.sum_sub_distrib
    _ = ∑ i, (t - a) * ((t + a) * x i ^ 2 - 2 * (x i * y i)) :=
      Finset.sum_congr (Eq.refl Finset.univ) (fun i _ => rowDifference n x y t a i)
    _ = (t - a) * ∑ i, ((t + a) * x i ^ 2 - 2 * (x i * y i)) :=
      Eq.symm (Finset.mul_sum Finset.univ (fun i => (t + a) * x i ^ 2 - 2 * (x i * y i)) (t - a))
    _ = (t - a) * ((t + a) * energy n x - 2 * cross n x y) :=
      congrArg (fun v => (t - a) * v) (collect n x y (t + a) 2)

theorem normalFactor (S T t a : ℝ) (h : a * S = T) :
    (t + a) * S - 2 * T = (t - a) * S := by
  calc
    (t + a) * S - 2 * T = (t + a) * S - 2 * (a * S) :=
      congrArg (fun v => (t + a) * S - 2 * v) (Eq.symm h)
    _ = t * S + a * S - (a * S + a * S) :=
      congrArg₂ (fun p q => p - q) (add_mul t a S) (two_mul (a * S))
    _ = t * S - a * S := add_sub_add_right_eq_sub (t * S) (a * S) (a * S)
    _ = (t - a) * S := Eq.symm (sub_mul t a S)

theorem gap (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ) (h : a * energy n x = cross n x y) :
    loss n x y t - loss n x y a = energy n x * (t - a) ^ 2 := by
  calc
    loss n x y t - loss n x y a =
        (t - a) * ((t + a) * energy n x - 2 * cross n x y) := difference n x y t a
    _ = (t - a) * ((t - a) * energy n x) :=
      congrArg (fun v => (t - a) * v) (normalFactor (energy n x) (cross n x y) t a h)
    _ = (t - a) * (t - a) * energy n x := Eq.symm (mul_assoc (t - a) (t - a) (energy n x))
    _ = energy n x * ((t - a) * (t - a)) := mul_comm ((t - a) * (t - a)) (energy n x)
    _ = energy n x * (t - a) ^ 2 := congrArg (fun v => energy n x * v) (Eq.symm (sq (t - a)))

end Fit
