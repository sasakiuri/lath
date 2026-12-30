import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/- The dimension belongs to the function domain. In particular, the two
   arguments of dot share a domain even when it is empty. -/
namespace Coordinates

noncomputable def plus (n : ℕ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i + y i

noncomputable def minus (n : ℕ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i - y i

noncomputable def scale (n : ℕ) (a : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a * x i

noncomputable def zeros (n : ℕ) : Fin n → ℝ := fun _ => 0

noncomputable def dot (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

noncomputable def lengthSquared (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  dot n x x

theorem sameEmpty (x y : Fin 0 → ℝ) : x = y :=
  funext (fun i => Fin.elim0 i)

theorem dotEmpty (x y : Fin 0 → ℝ) : dot 0 x y = 0 :=
  Fin.sum_univ_zero (fun i => x i * y i)

theorem scaleZero (n : ℕ) (a : ℝ) : scale n a (zeros n) = zeros n :=
  funext (fun _ => mul_zero a)

theorem dotSymmetry (n : ℕ) (x y : Fin n → ℝ) : dot n x y = dot n y x :=
  Finset.sum_congr (Eq.refl Finset.univ) (fun i _ => mul_comm (x i) (y i))

theorem dotSelf (n : ℕ) (x : Fin n → ℝ) : lengthSquared n x = ∑ i, x i ^ 2 :=
  Finset.sum_congr (Eq.refl Finset.univ) (fun i _ => (pow_two (x i)).symm)

theorem dotAddLeft (n : ℕ) (x y z : Fin n → ℝ) :
    dot n (plus n x y) z = dot n x z + dot n y z := by
  calc
    dot n (plus n x y) z = ∑ i, (x i * z i + y i * z i) :=
      Finset.sum_congr (Eq.refl Finset.univ) (fun i _ => add_mul (x i) (y i) (z i))
    _ = dot n x z + dot n y z := Finset.sum_add_distrib

theorem dotAddRight (n : ℕ) (x y z : Fin n → ℝ) :
    dot n x (plus n y z) = dot n x y + dot n x z :=
  (dotSymmetry n x (plus n y z)).trans ((dotAddLeft n y z x).trans
    (congrArg₂ (fun u v => u + v) (dotSymmetry n y x) (dotSymmetry n z x)))

theorem dotSubLeft (n : ℕ) (x y z : Fin n → ℝ) :
    dot n (minus n x y) z = dot n x z - dot n y z := by
  calc
    dot n (minus n x y) z = ∑ i, (x i * z i - y i * z i) :=
      Finset.sum_congr (Eq.refl Finset.univ) (fun i _ => sub_mul (x i) (y i) (z i))
    _ = dot n x z - dot n y z := Finset.sum_sub_distrib

theorem dotSubRight (n : ℕ) (x y z : Fin n → ℝ) :
    dot n x (minus n y z) = dot n x y - dot n x z :=
  (dotSymmetry n x (minus n y z)).trans ((dotSubLeft n y z x).trans
    (congrArg₂ (fun u v => u - v) (dotSymmetry n y x) (dotSymmetry n z x)))

theorem dotScaleLeft (n : ℕ) (a : ℝ) (x y : Fin n → ℝ) :
    dot n (scale n a x) y = a * dot n x y := by
  calc
    dot n (scale n a x) y = ∑ i, a * (x i * y i) :=
      Finset.sum_congr (Eq.refl Finset.univ) (fun i _ => mul_assoc a (x i) (y i))
    _ = a * dot n x y := Eq.symm (Finset.mul_sum Finset.univ (fun i => x i * y i) a)

theorem dotScaleRight (n : ℕ) (a : ℝ) (x y : Fin n → ℝ) :
    dot n x (scale n a y) = a * dot n x y :=
  (dotSymmetry n x (scale n a y)).trans ((dotScaleLeft n a y x).trans
    (congrArg (fun u => a * u) (dotSymmetry n y x)))

noncomputable def pair (a b : ℝ) : Fin 2 → ℝ := ![a, b]

theorem dotPair (a b c d : ℝ) :
    dot 2 (pair a b) (pair c d) = a * c + b * d :=
  Fin.sum_univ_two (fun i => pair a b i * pair c d i)

theorem swappedPair : dot 2 (pair 1 2) (pair 2 1) = 4 := by
  calc
    dot 2 (pair 1 2) (pair 2 1) = 1 * 2 + 2 * 1 := dotPair 1 2 2 1
    _ = 2 + 2 := congrArg₂ (fun u v => u + v) (one_mul 2) (mul_one 2)
    _ = 4 := two_add_two_eq_four

end Coordinates
