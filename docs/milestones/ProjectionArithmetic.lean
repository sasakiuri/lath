import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Eq

theorem firstNumerator : (2 : ℝ) * 5 - 4 * 1 = 6 := by norm_num
theorem secondNumerator : (1 : ℝ) * 5 - 4 * 2 = 0 - 3 := by norm_num
theorem cancelNumerators : (1 : ℝ) * 6 + 2 * (0 - 3) = 0 := by norm_num
