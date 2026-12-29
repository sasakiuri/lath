import Mathlib.Data.Real.Basic

theorem castFraction : (↑((2 : ℚ) / 4) : ℝ) = (↑((1 : ℚ) / 2) : ℝ) := by
  have h : (2 : ℚ) / 4 = 1 / 2 := Eq.trans (Eq.symm (Rat.divInt_eq_div _ _)) (Eq.symm (Eq.trans (Eq.symm (Rat.divInt_eq_div _ _)) (Iff.mpr (Rat.divInt_eq_iff (of_decide_eq_true rfl) (of_decide_eq_true rfl)) rfl)))
  exact congrArg Rat.cast h

theorem castEqual (x y : ℚ) (h : x = y) : (↑x : ℝ) = (↑y : ℝ) :=
  congrArg Rat.cast h

theorem cancelFactor (T S : ℝ) (h : S ≠ 0) : (T / S) * S = T :=
  div_mul_cancel₀ _ h

theorem positiveFactor (T S : ℝ) (h : 0 < S) : (T / S) * S = T :=
  div_mul_cancel₀ _ (ne_of_gt h)

theorem zeroDenominator (T : ℝ) : T / 0 = 0 := div_zero _

theorem zeroFactor (T : ℝ) : (T / 0) * 0 = 0 := mul_zero _
