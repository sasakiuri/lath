import NormalEquations.Criterion

namespace NormalEquations

open Coordinates Rectangular Geometry Sample Fit

noncomputable def single (a : ℝ) : Fin 1 → ℝ := fun _ => a

noncomputable def oneColumn (n : ℕ) (x : Fin n → ℝ) : Fin n → Fin 1 → ℝ :=
  fun i _ => x i

theorem columnAct (n : ℕ) (x : Fin n → ℝ) (a : ℝ) :
    act n 1 (oneColumn n x) (single a) = scale n a x :=
  funext (fun i => Eq.trans (Fin.sum_univ_one (fun _ => x i * a)) (mul_comm (x i) a))

theorem columnRemainder (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    remainder n 1 (oneColumn n x) y (single a) = residual n x y a :=
  congrArg (fun z => minus n y z) (columnAct n x a)

theorem columnCost (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    cost n 1 (oneColumn n x) y (single a) = loss n x y a :=
  Eq.trans (congrArg (fun z => lengthSquared n z) (columnRemainder n x y a))
    (Eq.symm (lossLength n x y a))

theorem columnProduct (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    act 1 n (transpose n 1 (oneColumn n x)) (remainder n 1 (oneColumn n x) y (single a)) =
      single (dot n x (residual n x y a)) :=
  congrArg (fun z => act 1 n (transpose n 1 (oneColumn n x)) z) (columnRemainder n x y a)

theorem singleZero (c : ℝ) : single c = zeros 1 ↔ c = 0 :=
  Iff.intro (fun h => congrFun h ⟨0, of_decide_eq_true (Eq.refl true)⟩)
    (fun h => congrArg single h)

theorem columnNormal (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    normal n 1 (oneColumn n x) y (single a) ↔ a * energy n x = cross n x y :=
  Iff.intro
    (fun h => Iff.mp (normalIff n x y a)
      (Iff.mp (singleZero (dot n x (residual n x y a)))
        (Eq.trans (Eq.symm (columnProduct n x y a)) h)))
    (fun h => Eq.trans (columnProduct n x y a)
      (Iff.mpr (singleZero (dot n x (residual n x y a))) (Iff.mpr (normalIff n x y a) h)))


theorem columnMovement (n : ℕ) (x : Fin n → ℝ) (t a : ℝ) :
    lengthSquared n (act n 1 (oneColumn n x) (minus 1 (single t) (single a))) =
      energy n x * (t - a) ^ 2 :=
  Eq.trans (congrArg (fun z => lengthSquared n z) (columnAct n x (t - a)))
    (lengthScale n x (t - a))

theorem columnGap (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ) (h : a * energy n x = cross n x y) :
    loss n x y t - loss n x y a = energy n x * (t - a) ^ 2 :=
  Eq.trans (Eq.symm (congrArg₂ (fun c d => c - d) (columnCost n x y t) (columnCost n x y a)))
    (Eq.trans (costGap n 1 (oneColumn n x) y (single a)
      (Iff.mpr (columnNormal n x y a) h) (single t)) (columnMovement n x t a))

theorem columnMinimum (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    minimum n 1 (oneColumn n x) y (single a) ↔ optimal n x y a :=
  Iff.intro
    (fun h t => le_of_eq_of_le (Eq.symm (columnCost n x y a))
      (le_of_le_of_eq (h (single t)) (columnCost n x y t)))
    (fun h => minimizes n 1 (oneColumn n x) y (single a)
      (Iff.mpr (columnNormal n x y a) (optimalNormal n x y a h)))

end NormalEquations
