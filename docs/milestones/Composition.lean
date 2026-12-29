import Init.Data.Function

namespace Examples

universe u v w

def compose {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) (x : A) : C :=
  g (f x)

end Examples
