import Coordinates.Vectors
import Mathlib.Data.Matrix.Mul

/- Compare the coordinate operations with Mathlib in both directions.
   The first four equalities hold by reduction alone. -/
namespace DotComparison

open Coordinates

theorem addition (n : ℕ) (x y : Fin n → ℝ) : plus n x y = x + y := rfl

theorem subtraction (n : ℕ) (x y : Fin n → ℝ) : minus n x y = x - y := rfl

theorem scaling (n : ℕ) (a : ℝ) (x : Fin n → ℝ) : scale n a x = a • x := rfl

theorem product (n : ℕ) (x y : Fin n → ℝ) : dot n x y = dotProduct x y := rfl

theorem fromLibrary (n : ℕ) (a : ℝ) (x y z : Fin n → ℝ) :
    dot n x y = dot n y x ∧
    dot n (plus n x y) z = dot n x z + dot n y z ∧
    dot n x (plus n y z) = dot n x y + dot n x z ∧
    dot n (minus n x y) z = dot n x z - dot n y z ∧
    dot n x (minus n y z) = dot n x y - dot n x z ∧
    dot n (scale n a x) y = a * dot n x y ∧
    dot n x (scale n a y) = a * dot n x y :=
  ⟨dotProduct_comm x y, add_dotProduct x y z, dotProduct_add x y z,
   sub_dotProduct x y z, dotProduct_sub x y z, smul_dotProduct a x y, dotProduct_smul a x y⟩

theorem toLibrary (n : ℕ) (a : ℝ) (x y z : Fin n → ℝ) :
    dotProduct x y = dotProduct y x ∧
    dotProduct (x + y) z = dotProduct x z + dotProduct y z ∧
    dotProduct x (y + z) = dotProduct x y + dotProduct x z ∧
    dotProduct (x - y) z = dotProduct x z - dotProduct y z ∧
    dotProduct x (y - z) = dotProduct x y - dotProduct x z ∧
    dotProduct (a • x) y = a * dotProduct x y ∧
    dotProduct x (a • y) = a * dotProduct x y :=
  ⟨dotSymmetry n x y, dotAddLeft n x y z, dotAddRight n x y z,
   dotSubLeft n x y z, dotSubRight n x y z, dotScaleLeft n a x y, dotScaleRight n a x y⟩

theorem zeroDimension (x y : Fin 0 → ℝ) : x = y ∧ dotProduct x y = 0 :=
  ⟨sameEmpty x y, dotEmpty x y⟩

theorem twoDimensions : dotProduct ![(1 : ℝ), 2] ![2, 1] = 4 :=
  swappedPair

end DotComparison
