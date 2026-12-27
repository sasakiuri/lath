import Mathlib.Data.Real.Basic

theorem reverseOnce (a b : ℕ) (h : a = b) : b = a := by
  have rev : b = a := Eq.symm h
  exact rev

theorem withCalculation (a b c : ℕ) (h : a = b) (k : a = c) : b = c := by
  have rev : b = a := Eq.symm h
  calc
    b = a := rev
    _ = c := k

theorem reverseChain (a b c : ℕ) (h : a = b) (k : b = c) : c = a := by
  have across : a = c := by
    calc
      a = b := h
      _ = c := k
  have rev : c = a := Eq.symm across
  exact rev
