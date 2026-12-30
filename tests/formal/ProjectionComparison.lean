import Geometry.Projection

namespace ProjectionComparison

open Geometry Coordinates Fit Sample

-- Carry the two hypotheses across the same equivalence. Each argument
-- must then deliver the entire statement proved by the other one.
theorem byGeometry (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ) (h : a * energy n x = cross n x y) :
    loss n x y t - loss n x y a = energy n x * (t - a) ^ 2 :=
  geometricGap n x y t a (Iff.mpr (normalIff n x y a) h)

theorem byRows (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ)
    (h : perpendicular n x (residual n x y a)) :
    loss n x y t - loss n x y a = energy n x * (t - a) ^ 2 :=
  gap n x y t a (Iff.mp (normalIff n x y a) h)

-- Use a coordinate criterion that is independent of the fitted values.
theorem uniqueIffNonzero (n : ℕ) (x y : Fin n → ℝ) :
    (∀ a b : ℝ, optimal n x y a → optimal n x y b → a = b) ↔ ∃ i, x i ≠ 0 :=
  Iff.trans (uniqueCoefficientIff n x y) (positiveIff n x)

end ProjectionComparison
