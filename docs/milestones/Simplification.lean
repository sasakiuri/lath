import Mathlib.Data.Real.Basic

theorem removeUnits (x : ℕ) : (x + 0) * 1 = x := by
  have identity1 : x + 0 = x := add_zero x
  have identity2 : x * 1 = x := mul_one x
  calc
    (x + 0) * 1 = x * 1 := by rw (occs := .pos [1]) [identity1]
    _ = x := by rw (occs := .pos [1]) [identity2]

theorem unitsOnTheLeft (x : ℝ) : 1 * (0 + x) = x := by
  have inner : 0 + x = x := zero_add x
  have outer : 1 * x = x := one_mul x
  calc
    1 * (0 + x) = 1 * x := by rw (occs := .pos [1]) [inner]
    _ = x := by rw (occs := .pos [1]) [outer]

theorem balance (x : ℕ) : 1 * (0 + x) = (x + 0) * 1 := by
  have leftSum : 0 + x = x := zero_add x
  have leftProduct : 1 * x = x := one_mul x
  have rightProduct : x * 1 = x := mul_one x
  have rightSum : x + 0 = x := add_zero x
  calc
    1 * (0 + x) = 1 * x := by rw (occs := .pos [1]) [leftSum]
    _ = x := by rw (occs := .pos [1]) [leftProduct]
    _ = x * 1 := by rw (occs := .pos [1]) [← rightProduct]
    _ = (x + 0) * 1 := by rw (occs := .pos [1]) [← rightSum]

theorem secondSummand (x : ℝ) : x + x = x + ((x + 0) * 1) := by
  have product : x * 1 = x := mul_one x
  have sum : x + 0 = x := add_zero x
  calc
    x + x = x + x * 1 := by rw (occs := .pos [2]) [← product]
    _ = x + ((x + 0) * 1) := by rw (occs := .pos [2]) [← sum]
