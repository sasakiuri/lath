import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Eq

theorem firstRowValue : (1 : ℝ) * 1 + 2 * 0 + 0 * 2 = 1 := by norm_num
theorem secondRowValue : (0 : ℝ) * 1 + 1 * 0 + 3 * 2 = 6 := by norm_num
theorem firstColumnValue : (1 : ℝ) * 2 + 0 * 1 = 2 := by norm_num
theorem secondColumnValue : (2 : ℝ) * 2 + 1 * 1 = 5 := by norm_num
theorem thirdColumnValue : (0 : ℝ) * 2 + 3 * 1 = 3 := by norm_num
theorem rowProduct : (1 : ℝ) * 2 + 6 * 1 = 8 := by norm_num
theorem columnProduct : (1 : ℝ) * 2 + 0 * 5 + 2 * 3 = 8 := by norm_num
