import Rectangular.MatrixAction
import Geometry.Projection

namespace NormalEquations

open Coordinates Rectangular Geometry Sample

noncomputable def remainder (m n : ℕ) (A : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) (u : Fin n → ℝ) : Fin m → ℝ :=
  minus m b (act m n A u)

noncomputable def cost (m n : ℕ) (A : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) (u : Fin n → ℝ) : ℝ :=
  lengthSquared m (remainder m n A b u)

def normal (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (u : Fin n → ℝ) : Prop :=
  act n m (transpose m n A) (remainder m n A b u) = zeros n

def minimum (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, cost m n A b u ≤ cost m n A b v

theorem actSub (m n : ℕ) (A : Fin m → Fin n → ℝ) (v u : Fin n → ℝ) :
    act m n A (minus n v u) = minus m (act m n A v) (act m n A u) :=
  funext (fun i => dotSubRight n (A i) v u)

theorem shiftRemainder (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (v u : Fin n → ℝ) :
    remainder m n A b v = minus m (remainder m n A b u) (act m n A (minus n v u)) :=
  Eq.trans (funext (fun i => Eq.symm
    (sub_sub_sub_cancel_right (b i) (act m n A v i) (act m n A u i))))
    (congrArg (fun z => minus m (remainder m n A b u) z) (Eq.symm (actSub m n A v u)))

theorem againstZero (n : ℕ) (w : Fin n → ℝ) : dot n w (zeros n) = 0 :=
  Finset.sum_eq_zero (fun j _ => mul_zero (w j))

theorem orthogonalImage (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (hu : normal m n A b u) (w : Fin n → ℝ) :
    perpendicular m (remainder m n A b u) (act m n A w) := by
  calc
    dot m (remainder m n A b u) (act m n A w) = dot m (act m n A w) (remainder m n A b u) :=
      dotSymmetry m (remainder m n A b u) (act m n A w)
    _ = dot n w (act n m (transpose m n A) (remainder m n A b u)) :=
      transposeDot m n A w (remainder m n A b u)
    _ = dot n w (zeros n) := congrArg (fun z => dot n w z) hu
    _ = 0 := againstZero n w

theorem costGap (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (hu : normal m n A b u) (v : Fin n → ℝ) :
    cost m n A b v - cost m n A b u = lengthSquared m (act m n A (minus n v u)) :=
  Iff.mpr sub_eq_iff_eq_add' (Eq.trans
    (congrArg (fun z => lengthSquared m z) (shiftRemainder m n A b v u))
    (orthogonalDifference m (remainder m n A b u) (act m n A (minus n v u))
      (orthogonalImage m n A b u hu (minus n v u))))

theorem lengthNonnegative (m : ℕ) (z : Fin m → ℝ) : 0 ≤ lengthSquared m z :=
  le_of_le_of_eq (nonnegative m z) (Eq.symm (dotSelf m z))

theorem minimizes (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (u : Fin n → ℝ)
    (hu : normal m n A b u) : minimum m n A b u :=
  fun v => Iff.mp sub_nonneg (le_of_le_of_eq (lengthNonnegative m (act m n A (minus n v u)))
    (Eq.symm (costGap m n A b u hu v)))

theorem equalCost (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (hu : normal m n A b u) (v : Fin n → ℝ) (hv : minimum m n A b v) :
    cost m n A b v = cost m n A b u :=
  le_antisymm (hv u) (minimizes m n A b u hu v)

theorem zeroMovement (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (hu : normal m n A b u) (v : Fin n → ℝ) (hv : minimum m n A b v) :
    energy m (act m n A (minus n v u)) = 0 :=
  Eq.trans (Eq.symm (dotSelf m (act m n A (minus n v u))))
    (Eq.trans (Eq.symm (costGap m n A b u hu v))
      (Iff.mpr sub_eq_zero (equalCost m n A b u hu v hv)))

theorem sameFit (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (hu : normal m n A b u) (v : Fin n → ℝ) (hv : minimum m n A b v) :
    act m n A v = act m n A u :=
  funext (fun i => Iff.mp sub_eq_zero (Eq.trans
    (Eq.symm (congrFun (actSub m n A v u) i))
    (zeroEntry m (act m n A (minus n v u)) (zeroMovement m n A b u hu v hv) i)))

theorem unique (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (hu : normal m n A b u) (hinj : Function.Injective (act m n A))
    (v : Fin n → ℝ) (hv : minimum m n A b v) : v = u :=
  hinj (sameFit m n A b u hu v hv)

theorem exactNormal (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin n → ℝ) (heq : act m n A u = b) : normal m n A b u :=
  funext (fun j => Eq.trans
    (congrArg (fun z => dot m (transpose m n A j) z)
      (funext (fun i => Iff.mpr sub_eq_zero (Eq.symm (congrFun heq i)))))
    (againstZero m (transpose m n A j)))

end NormalEquations
