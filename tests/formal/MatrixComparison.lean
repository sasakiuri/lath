import Rectangular.MatrixAction
import Mathlib.Data.Matrix.Mul

namespace MatrixComparison

open Matrix

theorem action (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    Rectangular.act m n A u = A *ᵥ u := rfl

theorem flip (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Rectangular.transpose m n A = Aᵀ := rfl

theorem byLibrary (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    Coordinates.dot m (Rectangular.act m n A u) v =
      Coordinates.dot n u (Rectangular.act n m (Rectangular.transpose m n A) v) := by
  change (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v)
  rw [dotProduct_comm (A *ᵥ u), Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
      dotProduct_comm (v ᵥ* A)]

theorem byCoordinates (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    v ⬝ᵥ (A *ᵥ u) = (v ᵥ* A) ⬝ᵥ u := by
  rw [dotProduct_comm v, ← Matrix.mulVec_transpose A v, dotProduct_comm (Aᵀ *ᵥ v)]
  exact Rectangular.transposeDot m n A u v

end MatrixComparison
