import Mathlib.Data.Real.Basic

namespace Examples

theorem exchange (a b c : ℝ) : a * (b * c) = b * (a * c) :=
  mul_left_comm a b c

theorem inverseUnique {x y z : ℝ} (hy : x * y = 1) (hz : x * z = 1) : y = z :=
  inv_unique hy hz

end Examples
