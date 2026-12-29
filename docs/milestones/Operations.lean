import Mathlib.Algebra.Group.Basic

namespace Examples

universe u

theorem associate {A : Type u} [p : CommSemigroup A] (a b c : A) :
    p.mul (p.mul a b) c = p.mul a (p.mul b c) :=
  p.mul_assoc a b c

theorem exchange {A : Type u} [p : CommSemigroup A] (a b : A) :
    p.mul a b = p.mul b a :=
  p.mul_comm a b

theorem identities {A : Type u} [p : CommMonoid A] (a : A) :
    p.mul p.one a = a ∧ p.mul a p.one = a :=
  And.intro (p.one_mul a) (p.mul_one a)

theorem inherited {A : Type u} [p : CommMonoid A] (a b c : A) :
    p.mul (p.mul a b) c = p.mul a (p.mul b c) ∧ p.mul a b = p.mul b a :=
  And.intro (p.mul_assoc a b c) (p.mul_comm a b)

theorem selectFirst {A : Type u} [p : CommSemigroup A] (q : CommSemigroup A) (a b : A) :
    p.mul a b = p.mul b a ∧ q.mul a b = q.mul b a :=
  And.intro (p.mul_comm a b) (q.mul_comm a b)

theorem selectSecond {A : Type u} (p : CommMonoid A) [q : CommMonoid A] (a b : A) :
    q.mul q.one a = a ∧ p.mul b p.one = b :=
  And.intro (q.one_mul a) (p.mul_one b)

end Examples
