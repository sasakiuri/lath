import Mathlib.Data.Real.Basic
noncomputable def LathProject0 : ℕ := 0
noncomputable def LathProject1 : ℕ := 1
noncomputable def LathProject2 : ℕ := LathProject0 + LathProject1
noncomputable def LathProject3 (n : ℕ) : ℕ := n + LathProject2
theorem LathProject4 : LathProject2 = LathProject2 := rfl
theorem LathProject5 : LathProject2 = LathProject2 := LathProject4
theorem LathProject6 : LathProject2 = LathProject2 := rfl
noncomputable def LathProject7 : ℕ := 2
theorem LathProject8 (x : ℝ) : x < x + 1 := lt_add_one x
noncomputable def LathProject9 : ℕ := LathProject2 + LathProject7
theorem LathProject10 : LathProject2 = LathProject2 := LathProject5
theorem LathProject11 : LathProject2 = LathProject2 := LathProject10
theorem LathProject12 (n m : ℕ) (h k : n = m) : m = n := Eq.symm h
