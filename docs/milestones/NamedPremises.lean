import Mathlib.Data.Real.Basic

theorem firstChoice (a b : ℕ) (h k : a = b) : b = a := by
  have rev : b = a := Eq.symm h
  exact rev

theorem secondChoice (a b : ℕ) (h k : a = b) : b = a := by
  have rev : b = a := Eq.symm k
  exact rev

theorem localChoice (a b : ℕ) (h k : a = b) : b = a := by
  have saved : a = b := k
  have rev : b = a := Eq.symm saved
  exact rev
