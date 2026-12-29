import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Eq

theorem sumTwoSquares : (1 : ℝ) ^ 2 + 2 ^ 2 = 5 := by norm_num
theorem sumTwoProducts : (1 : ℝ) * 2 + 2 * 1 = 4 := by norm_num
theorem twoAtZero : ((2 : ℝ) - 0 * 1) ^ 2 + (1 - 0 * 2) ^ 2 = 5 := by norm_num
theorem pairOffset : (5 : ℝ) * 5 = 9 + 4 * 4 := by norm_num

theorem sumThreeSquares : (1 : ℝ) ^ 2 + 2 ^ 2 + 1 ^ 2 = 6 := by norm_num
theorem sumThreeProducts : (1 : ℝ) * 2 + 2 * 1 + 1 * 2 = 6 := by norm_num
theorem lossAtOne : ((2 : ℝ) - 1 * 1) ^ 2 + (1 - 1 * 2) ^ 2 + (2 - 1 * 1) ^ 2 = 3 := by
  norm_num

theorem lossWithoutInputs (t : ℝ) : (2 - t * 0) ^ 2 + (1 - t * 0) ^ 2 = 5 := by
  norm_num

theorem fiveMinusFour : (5 : ℝ) - 4 = 1 := by norm_num
