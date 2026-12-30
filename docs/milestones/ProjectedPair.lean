import Geometry.Projection
import Observed.FitExamples
import ProjectionArithmetic

namespace Geometry

open Coordinates Fit Observed

theorem fiveNonzero : (5 : ℝ) ≠ 0 :=
  ne_of_gt (lt_of_lt_of_eq positiveTwo energyTwo)

theorem subtractFraction (x y : ℝ) :
    y - 4 / 5 * x = (y * 5 - 4 * x) / 5 :=
  Eq.trans (congrArg (fun v => y - v) (div_mul_eq_mul_div 4 5 x)) (sub_div' fiveNonzero)

noncomputable def remainderTwo : Fin 2 → ℝ := residual 2 xTwo yTwo (4 / 5)

theorem firstCoordinate : remainderTwo ⟨0, of_decide_eq_true rfl⟩ = 6 / 5 :=
  Eq.trans (subtractFraction 1 2) (congrArg (fun v => v / 5) firstNumerator)

theorem secondCoordinate : remainderTwo ⟨1, of_decide_eq_true rfl⟩ = (0 - 3) / 5 :=
  Eq.trans (subtractFraction 2 1) (congrArg (fun v => v / 5) secondNumerator)

theorem cancelPair : dot 2 xTwo remainderTwo = 0 := by
  calc
    dot 2 xTwo remainderTwo =
        1 * remainderTwo ⟨0, of_decide_eq_true rfl⟩ + 2 * remainderTwo ⟨1, of_decide_eq_true rfl⟩ :=
      Fin.sum_univ_two (fun i => xTwo i * remainderTwo i)
    _ = 1 * (6 / 5) + 2 * ((0 - 3) / 5) :=
      congrArg₂ (fun b c => 1 * b + 2 * c) firstCoordinate secondCoordinate
    _ = 1 * 6 / 5 + 2 * (0 - 3) / 5 :=
      congrArg₂ (fun b c => b + c) (mul_div_assoc' 1 6 5) (mul_div_assoc' 2 (0 - 3) 5)
    _ = (1 * 6 + 2 * (0 - 3)) / 5 := Eq.symm (add_div (1 * 6) (2 * (0 - 3)) 5)
    _ = 0 / 5 := congrArg (fun v => v / 5) cancelNumerators
    _ = 0 := zero_div 5

theorem optimalPair : optimal 2 xTwo yTwo (4 / 5) :=
  Iff.mpr (optimalIff 2 xTwo yTwo (4 / 5)) cancelPair

theorem perpendicularPair : perpendicular 2 xTwo remainderTwo :=
  Iff.mpr (normalIff 2 xTwo yTwo (4 / 5)) normalTwo

theorem pairGap (t : ℝ) : loss 2 xTwo yTwo t - 9 / 5 = 5 * (t - 4 / 5) ^ 2 := by
  calc
    loss 2 xTwo yTwo t - 9 / 5 = loss 2 xTwo yTwo t - loss 2 xTwo yTwo (4 / 5) :=
      congrArg (fun v => loss 2 xTwo yTwo t - v) (Eq.symm minimumTwo)
    _ = Sample.energy 2 xTwo * (t - 4 / 5) ^ 2 := geometricGap 2 xTwo yTwo t (4 / 5) cancelPair
    _ = 5 * (t - 4 / 5) ^ 2 := congrArg (fun v => v * (t - 4 / 5) ^ 2) energyTwo

theorem arbitraryCoefficient (a : ℝ) :
    scale 2 a Observed.zeros = Coordinates.zeros 2 ∧
    perpendicular 2 Observed.zeros (residual 2 Observed.zeros yTwo a) :=
  And.intro (zeroFit 2 Observed.zeros energyZero a)
    (Iff.mp (optimalIff 2 Observed.zeros yTwo a) (zeroOptimal a))

theorem differentCoefficients :
    (0 : ℝ) ≠ 1 ∧ optimal 2 Observed.zeros yTwo 0 ∧ optimal 2 Observed.zeros yTwo 1 ∧
    scale 2 0 Observed.zeros = scale 2 1 Observed.zeros :=
  And.intro zero_ne_one (And.intro (zeroOptimal 0) (And.intro (zeroOptimal 1)
    (uniqueFit 2 Observed.zeros yTwo 0 1 (zeroOptimal 0) (zeroOptimal 1))))

theorem emptyResidual (x y : Fin 0 → ℝ) (a : ℝ) :
    perpendicular 0 x (residual 0 x y a) :=
  Iff.mp (optimalIff 0 x y a) (emptyOptimal x y a)

end Geometry
