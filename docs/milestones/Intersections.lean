import Mathlib.Data.Set.Image

namespace Examples

universe u v

theorem pullIntersection {A : Type u} {B : Type v} (f : A → B) (U V : Set B) :
    f ⁻¹' (U ∩ V) = (f ⁻¹' U) ∩ (f ⁻¹' V) :=
  Set.ext fun x => Iff.intro
    (fun (h : x ∈ f ⁻¹' (U ∩ V)) => And.intro (And.left h) (And.right h))
    (fun (k : x ∈ (f ⁻¹' U) ∩ (f ⁻¹' V)) => And.intro (And.left k) (And.right k))

theorem imageInclusion {A : Type u} {B : Type v} (f : A → B) (U V : Set A) :
    ∀ y ∈ f '' (U ∩ V), y ∈ (f '' U) ∩ (f '' V) := by
  intro y h
  obtain ⟨x, both, value⟩ := h
  exact And.intro ⟨x, And.left both, value⟩ ⟨x, And.right both, value⟩

def collapse : ℕ → ℕ := Function.const ℕ 0

theorem commonOutput : 0 ∈ (collapse '' {1}) ∩ (collapse '' {2}) :=
  And.intro ⟨1, Eq.refl 1, Eq.refl 0⟩ ⟨2, Eq.refl 2, Eq.refl 0⟩

theorem noJointWitness : 0 ∉ collapse '' ({1} ∩ {2}) := by
  intro member
  obtain ⟨x, both, output⟩ := member
  have same : 1 = 2 := Eq.trans (Eq.symm (And.left both)) (And.right both)
  exact Nat.zero_ne_one (Nat.succ.inj same)

theorem unequalImages : collapse '' ({1} ∩ {2}) ≠ (collapse '' {1}) ∩ (collapse '' {2}) := by
  intro equal
  have lifted := congrArg (fun S => 0 ∈ S) equal.symm
  exact noJointWitness (Eq.mp lifted commonOutput)

end Examples
