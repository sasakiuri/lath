import Mathlib.Data.Real.Basic

/- Public Lean controls for the mathematical proof roadmap.
   A path remembers both endpoints. Two paths of the same length need
   not have the same weight, even when they have the same endpoints. -/

namespace LathRoadmap

universe u v w
variable {V : Type u} {E : V → V → Type v} {a b c : V}

inductive Path (E : V → V → Type v) : V → V → Type (max u v) where
  | stop (a : V) : Path E a a
  | step {a b c : V} : E a b → Path E b c → Path E a c

namespace Path

def join {a b c : V} : Path E a b → Path E b c → Path E a c
  | .stop _, q => q
  | .step e p, q => .step e (join p q)

def weight {a b : V} {M : Type w} [AddMonoid M] (cost : ∀ {x y}, E x y → M) :
    Path E a b → M
  | .stop _ => 0
  | .step e p => cost e + weight cost p

theorem weight_join {M : Type w} [AddMonoid M] (cost : ∀ {x y}, E x y → M)
    (p : Path E a b) (q : Path E b c) :
    weight cost (join p q) = weight cost p + weight cost q := by
  induction p with
  | stop => simp [join, weight]
  | step e p ih =>
    simp only [join, weight]
    rw [ih, add_assoc]

theorem transport {d : V} (h : b = d) (p : Path E a b) :
    HEq (h ▸ p : Path E a d) p := by
  cases h
  rfl

def length (p : Path E a b) : ℕ := weight (fun _ => 1) p

def SameLength (p q : Path E a b) : Prop := length p = length q

def classLength : Quot (@SameLength V E a b) → ℕ :=
  Quot.lift length (fun _ _ h => h)

theorem classLength_join (p : Path E a b) (q : Path E b c) :
    classLength (Quot.mk _ (join p q)) = length p + length q :=
  weight_join (M := ℕ) (fun _ => 1) p q

-- Negative control for an attempted lift of arbitrary costs.
abbrev Loop := fun (_ _ : Unit) => ℕ

theorem cost_does_not_descend :
    ¬ ∃ f : Quot (@SameLength Unit Loop () ()) → ℕ,
      ∀ p, f (Quot.mk _ p) = weight (fun e => e) p := by
  rintro ⟨f, hf⟩
  let p : Path Loop () () := step 1 (stop ())
  let q : Path Loop () () := step 2 (stop ())
  have h : SameLength p q := rfl
  have bad : (1 : ℕ) = 2 := calc
    _ = f (Quot.mk _ p) := (hf p).symm
    _ = f (Quot.mk _ q) := congrArg f (Quot.sound h)
    _ = _ := hf q
  exact (by decide : (1 : ℕ) ≠ 2) bad

end Path
end LathRoadmap
