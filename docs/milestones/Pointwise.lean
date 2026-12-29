import Init.Data.Function

namespace Examples

universe u v w

def compose {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) (x : A) : C :=
  g (f x)

theorem composeIdentity {A : Type u} {B : Type v} (f : A → B) :
    compose id f = f :=
  funext (fun x => Eq.refl (f x))

theorem onNaturals : compose id Nat.succ = Nat.succ := composeIdentity Nat.succ

theorem onBooleans : compose id Bool.not = Bool.not := composeIdentity Bool.not

end Examples
