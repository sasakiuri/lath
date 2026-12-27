import Mathlib.Data.Real.Basic

theorem thirdAndSixth : (1 : ℚ) / 3 + 1 / 6 = 1 / 2 :=
  Eq.trans
    (congrArg₂ HAdd.hAdd
      (Eq.symm (Rat.divInt_eq_div _ _))
      (Eq.symm (Rat.divInt_eq_div _ _)))
    (Eq.trans
      (Rat.divInt_add_divInt _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      (Eq.symm (Eq.trans
        (Eq.symm (Rat.divInt_eq_div _ _))
        (Iff.mpr (Rat.divInt_eq_iff (of_decide_eq_true rfl) (of_decide_eq_true rfl)) rfl))))

theorem reduceFraction : (2 : ℚ) / 4 = 1 / 2 :=
  Eq.trans
    (Eq.symm (Rat.divInt_eq_div _ _))
    (Eq.symm (Eq.trans
      (Eq.symm (Rat.divInt_eq_div _ _))
      (Iff.mpr (Rat.divInt_eq_iff (of_decide_eq_true rfl) (of_decide_eq_true rfl)) rfl)))

theorem negativeDenominator : (3 : ℚ) / (-6) = -1 / 2 :=
  Eq.trans
    (Eq.symm (Rat.divInt_eq_div _ _))
    (Eq.symm (Eq.trans
      (Eq.symm (Rat.divInt_eq_div _ _))
      (Iff.mpr (Rat.divInt_eq_iff (of_decide_eq_true rfl) (of_decide_eq_true rfl)) rfl)))

theorem shiftInteger (z : ℤ) : (↑z : ℚ) < (↑z : ℚ) + 1 := lt_add_one (↑z : ℚ)

theorem cancel (x : ℚ) (h : x ≠ 0) : x / x = 1 := div_self h
