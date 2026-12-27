import Mathlib.Data.Real.Basic

theorem truncated : (2 : ℕ) - 5 = 0 := rfl

theorem signed : (2 : ℤ) - 5 = -3 := rfl

theorem negated : -((2 : ℤ) - 5) = 3 := rfl

theorem castFirst : (↑(2 : ℕ) : ℤ) - 5 = -3 := rfl

theorem castLast : (↑((2 : ℕ) - 5) : ℤ) = 0 := rfl

theorem difference (n : ℕ) (z : ℤ) :
    -((↑n : ℤ) - z) < -((↑n : ℤ) - z) + 1 := lt_add_one (-((↑n : ℤ) - z))
