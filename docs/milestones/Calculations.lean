import Mathlib.Algebra.Group.Basic

namespace Examples

universe u

theorem exchange {A : Type u} [p : CommSemigroup A] (a b c : A) :
    p.mul a (p.mul b c) = p.mul b (p.mul a c) := by
  calc
    p.mul a (p.mul b c) = p.mul (p.mul a b) c := Eq.symm (p.mul_assoc a b c)
    _ = p.mul (p.mul b a) c := congrArg (fun t => p.mul t c) (p.mul_comm a b)
    _ = p.mul b (p.mul a c) := p.mul_assoc b a c

theorem inverseUnique {A : Type u} [p : CommMonoid A] {x y z : A}
    (hy : p.mul x y = p.one) (hz : p.mul x z = p.one) : y = z := by
  calc
    y = p.mul p.one y := Eq.symm (p.one_mul y)
    _ = p.mul (p.mul x z) y := congrArg (fun t => p.mul t y) (Eq.symm hz)
    _ = p.mul (p.mul z x) y := congrArg (fun t => p.mul t y) (p.mul_comm x z)
    _ = p.mul z (p.mul x y) := p.mul_assoc z x y
    _ = p.mul z p.one := congrArg (fun t => p.mul z t) hy
    _ = z := p.mul_one z

end Examples
