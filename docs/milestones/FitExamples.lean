import Fit.BestSlope
import SampleArithmetic

namespace Observed

open Fit Sample

theorem identified (n : ℕ) (x y : Fin n → ℝ) (hs : 0 < energy n x) (a : ℝ)
    (ha : cross n x y / energy n x = a) :
    optimal n x y a ∧ (∀ t : ℝ, optimal n x y t → t = a) :=
  And.intro (Eq.mp (congrArg (fun v => optimal n x y v) ha) (bestSlope n x y hs))
    (fun t ht => Eq.trans (onlySlope n x y hs t ht) ha)

noncomputable def xTwo : Fin 2 → ℝ := ![1, 2]
noncomputable def yTwo : Fin 2 → ℝ := ![2, 1]

theorem energyTwo : energy 2 xTwo = 5 :=
  Eq.trans (Fin.sum_univ_two (fun i => xTwo i ^ 2)) sumTwoSquares

theorem crossTwo : cross 2 xTwo yTwo = 4 :=
  Eq.trans (Fin.sum_univ_two (fun i => xTwo i * yTwo i)) sumTwoProducts

theorem pairLoss (t : ℝ) : loss 2 xTwo yTwo t = (2 - t * 1) ^ 2 + (1 - t * 2) ^ 2 := by
  calc
    loss 2 xTwo yTwo t = ∑ i, (yTwo i - t * xTwo i) ^ 2 :=
      Eq.refl (∑ i, (yTwo i - t * xTwo i) ^ 2)
    _ = (2 - t * 1) ^ 2 + (1 - t * 2) ^ 2 :=
      Fin.sum_univ_two (fun i => (yTwo i - t * xTwo i) ^ 2)

theorem costAtOrigin : loss 2 xTwo yTwo 0 = 5 :=
  Eq.trans (pairLoss 0) twoAtZero

theorem positiveTwo : 0 < energy 2 xTwo :=
  positiveAt 2 xTwo ⟨0, of_decide_eq_true (Eq.refl true)⟩ one_ne_zero

theorem slopeTwo : cross 2 xTwo yTwo / energy 2 xTwo = 4 / 5 :=
  congrArg₂ (fun u v => u / v) crossTwo energyTwo

theorem optimumTwo :
    optimal 2 xTwo yTwo (4 / 5) ∧ (∀ t : ℝ, optimal 2 xTwo yTwo t → t = 4 / 5) :=
  identified 2 xTwo yTwo positiveTwo (4 / 5) slopeTwo

theorem normalTwo : 4 / 5 * energy 2 xTwo = cross 2 xTwo yTwo :=
  Eq.trans (congrArg (fun v => v * energy 2 xTwo) (Eq.symm slopeTwo))
    (solveNormal 2 xTwo yTwo positiveTwo)

theorem numerator : loss 2 xTwo yTwo (4 / 5) * 5 = 9 := by
  calc
    loss 2 xTwo yTwo (4 / 5) * 5 = loss 2 xTwo yTwo (4 / 5) * energy 2 xTwo :=
      congrArg (fun v => loss 2 xTwo yTwo (4 / 5) * v) (Eq.symm energyTwo)
    _ = loss 2 xTwo yTwo 0 * energy 2 xTwo - cross 2 xTwo yTwo * cross 2 xTwo yTwo :=
      scaledValue 2 xTwo yTwo (4 / 5) normalTwo
    _ = 5 * 5 - 4 * 4 :=
      congrArg₂ (fun p q => p - q)
        (congrArg₂ (fun u v => u * v) costAtOrigin energyTwo)
        (congrArg₂ (fun u v => u * v) crossTwo crossTwo)
    _ = 5 ^ 2 - 4 ^ 2 :=
      congrArg₂ (fun p q => p - q) (Eq.symm (sq 5)) (Eq.symm (sq 4))
    _ = (5 + 4) * (5 - 4) := sq_sub_sq 5 4
    _ = 9 * 1 := congrArg₂ (fun u v => u * v) fivePlusFour fiveMinusFour
    _ = 9 := MulOneClass.mul_one 9

theorem minimumTwo : loss 2 xTwo yTwo (4 / 5) = 9 / 5 :=
  Iff.mpr (eq_div_iff (ne_of_gt (lt_of_lt_of_eq positiveTwo energyTwo))) numerator

-- The repeated first pair occupies a different index.
noncomputable def xThree : Fin 3 → ℝ := ![1, 2, 1]
noncomputable def yThree : Fin 3 → ℝ := ![2, 1, 2]

theorem energyThree : energy 3 xThree = 6 :=
  Eq.trans (Fin.sum_univ_three (fun i => xThree i ^ 2)) sumThreeSquares

theorem crossThree : cross 3 xThree yThree = 6 :=
  Eq.trans (Fin.sum_univ_three (fun i => xThree i * yThree i)) sumThreeProducts

theorem positiveThree : 0 < energy 3 xThree :=
  positiveAt 3 xThree ⟨0, of_decide_eq_true (Eq.refl true)⟩ one_ne_zero

theorem slopeThree : cross 3 xThree yThree / energy 3 xThree = 1 :=
  Eq.trans (congrArg (fun v => v / energy 3 xThree) (Eq.trans crossThree (Eq.symm energyThree)))
    (div_self (ne_of_gt positiveThree))

theorem optimumThree :
    optimal 3 xThree yThree 1 ∧ (∀ t : ℝ, optimal 3 xThree yThree t → t = 1) :=
  identified 3 xThree yThree positiveThree 1 slopeThree

theorem tripleLoss (t : ℝ) : loss 3 xThree yThree t =
    (2 - t * 1) ^ 2 + (1 - t * 2) ^ 2 + (2 - t * 1) ^ 2 :=
  Fin.sum_univ_three (fun i => (yThree i - t * xThree i) ^ 2)

theorem minimumThree : loss 3 xThree yThree 1 = 3 :=
  Eq.trans (tripleLoss 1) lossAtOne

theorem distinctSlopes : (4 : ℝ) / 5 ≠ 1 := by
  intro h
  have equal : (4 : ℝ) = 5 :=
    Eq.trans (Iff.mp (div_eq_iff (ne_of_gt (lt_of_lt_of_eq positiveTwo energyTwo))) h) (MulOneClass.one_mul 5)
  exact one_ne_zero (Eq.trans (Eq.symm fiveMinusFour) (Iff.mpr sub_eq_zero (Eq.symm equal)))

theorem removingRow :
    cross 2 xTwo yTwo / energy 2 xTwo ≠ cross 3 xThree yThree / energy 3 xThree :=
  fun h => distinctSlopes (Eq.trans (Eq.symm slopeTwo) (Eq.trans h slopeThree))

noncomputable def zeros : Fin 2 → ℝ := Function.const (Fin 2) 0

theorem energyZero : energy 2 zeros = 0 :=
  allZero 2 zeros (fun _ => Eq.refl 0)

theorem zeroProduct : cross 2 zeros yTwo = 0 :=
  crossZero 2 zeros yTwo energyZero

theorem zeroLoss (t : ℝ) : loss 2 zeros yTwo t = 5 :=
  Eq.trans (Fin.sum_univ_two (fun i => (yTwo i - t * zeros i) ^ 2)) (lossWithoutInputs t)

theorem bothSlopes : loss 2 zeros yTwo 0 = 5 ∧ loss 2 zeros yTwo 1 = 5 :=
  And.intro (zeroLoss 0) (zeroLoss 1)

theorem zeroOptimal (t : ℝ) : optimal 2 zeros yTwo t :=
  everySlope 2 zeros yTwo energyZero t

theorem noUnconditionalUniqueness :
    ¬ (∀ n : ℕ, ∀ x : Fin n → ℝ, ∀ y : Fin n → ℝ, ∀ a b : ℝ,
      optimal n x y a → optimal n x y b → a = b) :=
  fun unique => zero_ne_one (unique 2 zeros yTwo 0 1 (zeroOptimal 0) (zeroOptimal 1))

theorem emptyCross (x y : Fin 0 → ℝ) : cross 0 x y = 0 :=
  Fin.sum_univ_zero (fun i => x i * y i)

theorem emptyLoss (x y : Fin 0 → ℝ) (t : ℝ) : loss 0 x y t = 0 :=
  Fin.sum_univ_zero (fun i => (y i - t * x i) ^ 2)

theorem emptyOptimal (x y : Fin 0 → ℝ) (t : ℝ) : optimal 0 x y t :=
  everySlope 0 x y (emptyEnergy x) t

end Observed
