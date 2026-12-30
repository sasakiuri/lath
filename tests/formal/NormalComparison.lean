import NormalEquations.TwoSolutions
import Observed.FitExamples
import Mathlib.Data.Matrix.Mul

namespace NormalComparison

open Matrix NormalEquations Observed

variable (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
  (b : Fin m → ℝ) (u : Fin n → ℝ)

theorem equation : normal m n A b u ↔ Aᵀ *ᵥ (b - A *ᵥ u) = 0 := Iff.rfl

theorem objective : cost m n A b u = (b - A *ᵥ u) ⬝ᵥ (b - A *ᵥ u) := rfl

theorem byNormal (h : Aᵀ *ᵥ (b - A *ᵥ u) = 0) (v : Fin n → ℝ) :
    (b - A *ᵥ u) ⬝ᵥ (b - A *ᵥ u) ≤ (b - A *ᵥ v) ⬝ᵥ (b - A *ᵥ v) :=
  minimizes m n A b u h v

theorem byInjective (h : Aᵀ *ᵥ (b - A *ᵥ u) = 0) (hi : Function.Injective A.mulVec)
    (v : Fin n → ℝ) (hv : ∀ w : Fin n → ℝ,
      (b - A *ᵥ v) ⬝ᵥ (b - A *ᵥ v) ≤ (b - A *ᵥ w) ⬝ᵥ (b - A *ᵥ w)) :
    v = u :=
  NormalEquations.unique m n A b u h hi v hv

theorem byGap (h : Aᵀ *ᵥ (b - A *ᵥ u) = 0) (v : Fin n → ℝ) :
    (b - A *ᵥ v) ⬝ᵥ (b - A *ᵥ v) - (b - A *ᵥ u) ⬝ᵥ (b - A *ᵥ u) =
      (A *ᵥ (v - u)) ⬝ᵥ (A *ᵥ (v - u)) :=
  costGap m n A b u h v

theorem noData (B : Fin 0 → Fin n → ℝ) (y : Fin 0 → ℝ) : minimum 0 n B y u :=
  minimizes 0 n B y u (exactNormal 0 n B y u (Coordinates.sameEmpty _ _))

theorem noParameters (B : Fin m → Fin 0 → ℝ) (v : Fin 0 → ℝ) : minimum m 0 B b v :=
  minimizes m 0 B b v (Coordinates.sameEmpty _ _)

theorem observedNormal : normal 2 1 (oneColumn 2 xTwo) yTwo (single (4 / 5)) :=
  (columnNormal 2 xTwo yTwo (4 / 5)).mpr normalTwo

theorem observedMinimum (v : Fin 1 → ℝ) : 9 / 5 ≤ cost 2 1 (oneColumn 2 xTwo) yTwo v :=
  le_of_eq_of_le ((columnCost 2 xTwo yTwo (4 / 5)).trans minimumTwo).symm
    (minimizes 2 1 (oneColumn 2 xTwo) yTwo (single (4 / 5)) observedNormal v)

theorem observedInjective : Function.Injective (Rectangular.act 2 1 (oneColumn 2 xTwo)) := by
  intro v w h
  have first (z : Fin 1 → ℝ) : Rectangular.act 2 1 (oneColumn 2 xTwo) z 0 = z 0 :=
    (Fin.sum_univ_one (fun i => (1 : ℝ) * z i)).trans (one_mul (z 0))
  have atZero := (first v).symm.trans ((congrFun h 0).trans (first w))
  funext i
  rw [Subsingleton.elim i 0]
  exact atZero

theorem observedUnique (v : Fin 1 → ℝ) (h : minimum 2 1 (oneColumn 2 xTwo) yTwo v) :
    v = single (4 / 5) :=
  NormalEquations.unique 2 1 (oneColumn 2 xTwo) yTwo _ observedNormal observedInjective v h

end NormalComparison
