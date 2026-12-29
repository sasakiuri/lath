import Mathlib.Data.Set.Image

namespace Examples

universe u v

def image {A : Type u} {B : Type v} (f : A → B) (S : Set A) : Set B :=
  fun y => ∃ x ∈ S, f x = y

def preimage {A : Type u} {B : Type v} (f : A → B) (T : Set B) : Set A :=
  fun x => f x ∈ T

theorem imageDefinition {A : Type u} {B : Type v} (f : A → B) (S : Set A) :
    image f S = f '' S :=
  Eq.refl (image f S)

theorem preimageDefinition {A : Type u} {B : Type v} (f : A → B) (T : Set B) :
    preimage f T = f ⁻¹' T :=
  Eq.refl (preimage f T)

theorem sendMember {A : Type u} {B : Type v} (f : A → B) (S : Set A) :
    ∀ x ∈ S, f x ∈ image f S :=
  fun x hx => ⟨x, hx, Eq.refl (f x)⟩

theorem findWitness {A : Type u} {B : Type v} (f : A → B) (S : Set A)
    (y : B) (h : y ∈ image f S) : ∃ x ∈ S, f x = y :=
  h

theorem pullMembership {A : Type u} {B : Type v} (f : A → B) (S : Set A) (T : Set B)
    (h : ∀ z ∈ S, f z ∈ T) : ∀ x ∈ S, x ∈ preimage f T :=
  fun x hx => h x hx

end Examples
