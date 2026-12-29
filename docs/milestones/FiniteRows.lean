import Mathlib.Algebra.BigOperators.Fin

namespace Examples

universe u

noncomputable def atPosition {A : Type u} {n : ℕ} (f : Fin n → A)
    (k : ℕ) (hk : k < n) : A := f ⟨k, hk⟩

noncomputable def energy (n : ℕ) (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, x i * x i

noncomputable def cross (n : ℕ) (x y : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, x i * y i

noncomputable def xs : Fin 3 → ℕ := ![1, 2, 1]
noncomputable def ys : Fin 3 → ℕ := ![2, 1, 2]

theorem noRows (x : Fin 0 → ℕ) : (∑ i : Fin 0, x i) = 0 :=
  Fin.sum_univ_zero x

theorem oneValue (x : Fin 1 → ℕ) : (∑ i : Fin 1, x i) = x ⟨0, of_decide_eq_true rfl⟩ :=
  Fin.sum_univ_one x

theorem firstAndLast :
    xs ⟨0, of_decide_eq_true rfl⟩ = xs ⟨2, of_decide_eq_true rfl⟩ := Eq.refl _

theorem repeatedEnergy : energy 3 xs = 6 :=
  Fin.sum_univ_three fun i => xs i * xs i

theorem repeatedCross : cross 3 xs ys = 6 :=
  Fin.sum_univ_three fun i => xs i * ys i

end Examples
