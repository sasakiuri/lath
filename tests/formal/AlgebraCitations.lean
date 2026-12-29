import Mathlib.Algebra.Group.Basic

namespace Examples

universe u

theorem exchange {A : Type u} [p : CommSemigroup A] (a b c : A) :
    p.mul a (p.mul b c) = p.mul b (p.mul a c) :=
  mul_left_comm a b c

theorem inverseUnique {A : Type u} [p : CommMonoid A] {x y z : A}
    (hy : p.mul x y = p.one) (hz : p.mul x z = p.one) : y = z :=
  inv_unique hy hz

end Examples
