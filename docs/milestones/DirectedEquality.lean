import Mathlib.Data.Real.Basic

theorem changeSecond (x y : ℕ) (h : x = y) : x + x = x + y := by
  exact by rw (occs := .pos [2]) [h]

theorem changeFirst (x y : ℝ) (h : x = y) : x + x = y + x := by
  exact by rw (occs := .pos [1]) [h]

theorem restoreSecond (x y : ℝ) (h : x = y) : y + y = y + x := by
  exact by rw (occs := .pos [2]) [← h]

theorem restoreFirst (x y : ℕ) (h : x = y) : y + y = x + y := by
  exact by rw (occs := .pos [1]) [← h]

theorem factorInside (x y : ℝ) (h : x = y) : x * x + x = x * y + x := by
  have pair : x * x + x = x * y + x := by rw (occs := .pos [2]) [h]
  exact pair

theorem twoLinks (x y : ℕ) (h k : x = y) : x * x = y * y := by
  calc
    x * x = x * y := by rw (occs := .pos [2]) [k]
    _ = y * y := by rw (occs := .pos [1]) [h]
