import Mathlib.Logic.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Basic

namespace Examples

universe u

theorem contrapositive (A B : Prop) (ab : A → B) (deny : ¬ B) : ¬ A :=
  Function.mt ab deny

theorem member {A : Type u} (x : A) (S T : Set A) (hx : x ∈ S) (sub : S ⊆ T) : x ∈ T :=
  Set.mem_of_mem_of_subset hx sub

theorem exchange {A : Type u} [p : CommSemigroup A] (a b c : A) :
    p.mul a (p.mul b c) = p.mul b (p.mul a c) :=
  mul_left_comm a b c

theorem inverseUnique {A : Type u} [p : CommMonoid A] {x y z : A}
    (hy : p.mul x y = p.one) (hz : p.mul x z = p.one) : y = z :=
  inv_unique hy hz

end Examples
