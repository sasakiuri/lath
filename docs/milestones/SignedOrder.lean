import Mathlib.Data.Real.Basic

theorem leftPositive (x y c : ℝ) (h : x < y) (hc : 0 < c)
    : c * x < c * y :=
  mul_lt_mul_of_pos_left h hc

theorem rightPositive (x y c : ℝ) (h : x < y) (hc : 0 < c)
    : x * c < y * c :=
  mul_lt_mul_of_pos_right h hc

theorem leftNegative (x y c : ℝ) (h : x < y) (hc : c < 0)
    : c * y < c * x :=
  mul_lt_mul_of_neg_left h hc

theorem rightNegative (x y c : ℝ) (h : x < y) (hc : c < 0)
    : y * c < x * c :=
  mul_lt_mul_of_neg_right h hc

theorem leftNonnegative (x y c : ℝ) (h : x ≤ y) (hc : 0 ≤ c)
    : c * x ≤ c * y :=
  mul_le_mul_of_nonneg_left h hc

theorem rightNonnegative (x y c : ℝ) (h : x ≤ y) (hc : 0 ≤ c)
    : x * c ≤ y * c :=
  mul_le_mul_of_nonneg_right h hc

theorem leftNonpositive (x y c : ℝ) (h : x ≤ y) (hc : c ≤ 0)
    : c * y ≤ c * x :=
  mul_le_mul_of_nonpos_left h hc

theorem rightNonpositive (x y c : ℝ) (h : x ≤ y) (hc : c ≤ 0)
    : y * c ≤ x * c :=
  mul_le_mul_of_nonpos_right h hc

theorem possiblyZero (x y c : ℝ) (h : x < y) (hc : 0 ≤ c)
    : x * c ≤ y * c :=
  mul_le_mul_of_nonneg_right (le_of_lt h) hc

theorem atZero (x y : ℝ) (h : x < y)
    : x * 0 ≤ y * 0 :=
  mul_le_mul_of_nonneg_right (le_of_lt h) (le_refl _)

theorem sumWeak (a b c d : ℝ) (first : a ≤ b) (second : c ≤ d)
    : a + c ≤ b + d :=
  add_le_add first second

theorem sumStrict (a b c d : ℝ) (first : a < b) (second : c < d)
    : a + c < b + d :=
  add_lt_add first second

theorem sumStrictFirst (a b c d : ℝ) (first : a < b) (second : c ≤ d)
    : a + c < b + d :=
  add_lt_add_of_lt_of_le first second

theorem sumStrictSecond (a b c d : ℝ) (first : a ≤ b) (second : c < d)
    : a + c < b + d :=
  add_lt_add_of_le_of_lt first second

theorem productWeak (a b c d : ℝ) (first : a ≤ b) (second : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b)
    : a * c ≤ b * d :=
  mul_le_mul first second hc hb

theorem productStrictFirst (a b c d : ℝ) (first : a < b) (second : c ≤ d) (hc : 0 < c) (hb : 0 ≤ b)
    : a * c < b * d :=
  mul_lt_mul first second hc hb

theorem productStrictSecond (a b c d : ℝ) (first : a ≤ b) (second : c < d) (ha : 0 < a) (hd : 0 ≤ d)
    : a * c < b * d :=
  mul_lt_mul_of_pos_of_nonneg first second ha hd

theorem differenceFactor (x y a b : ℝ) (h : x < y) (gap : 0 < b - a)
    : (b - a) * x < (b - a) * y :=
  mul_lt_mul_of_pos_left h gap
