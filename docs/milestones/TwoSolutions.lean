import NormalEquations.OneColumn

namespace NormalEquations

open Coordinates Rectangular

noncomputable def repeatedRow : Fin 1 → Fin 2 → ℝ := fun _ => pair 1 1

noncomputable def targetOne : Fin 1 → ℝ := single 1

noncomputable def unitLeft : Fin 2 → ℝ := pair 1 0

noncomputable def unitRight : Fin 2 → ℝ := pair 0 1

theorem leftFits : act 1 2 repeatedRow unitLeft = targetOne :=
  funext (fun _ => Eq.trans (dotPair 1 1 1 0)
    (Eq.trans (congrArg₂ (fun u v => u + v) (one_mul 1) (one_mul 0)) (add_zero 1)))

theorem rightFits : act 1 2 repeatedRow unitRight = targetOne :=
  funext (fun _ => Eq.trans (dotPair 1 1 0 1)
    (Eq.trans (congrArg₂ (fun u v => u + v) (one_mul 0) (one_mul 1)) (zero_add 1)))

theorem leftNormal : normal 1 2 repeatedRow targetOne unitLeft :=
  exactNormal 1 2 repeatedRow targetOne unitLeft leftFits

theorem rightNormal : normal 1 2 repeatedRow targetOne unitRight :=
  exactNormal 1 2 repeatedRow targetOne unitRight rightFits

theorem leftMinimum : minimum 1 2 repeatedRow targetOne unitLeft :=
  minimizes 1 2 repeatedRow targetOne unitLeft leftNormal

theorem rightMinimum : minimum 1 2 repeatedRow targetOne unitRight :=
  minimizes 1 2 repeatedRow targetOne unitRight rightNormal

theorem distinct : unitLeft ≠ unitRight :=
  fun h => one_ne_zero (congrFun h ⟨0, of_decide_eq_true (Eq.refl true)⟩)

theorem notInjective : ¬ Function.Injective (act 1 2 repeatedRow) :=
  fun h => distinct (h (Eq.trans leftFits (Eq.symm rightFits)))

theorem twoMinima :
    unitLeft ≠ unitRight ∧ minimum 1 2 repeatedRow targetOne unitLeft ∧
      minimum 1 2 repeatedRow targetOne unitRight :=
  And.intro distinct (And.intro leftMinimum rightMinimum)

end NormalEquations
