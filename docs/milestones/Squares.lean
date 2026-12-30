import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Sample

noncomputable def energy (n : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

theorem nonnegative (n : ℕ) (x : Fin n → ℝ) : 0 ≤ energy n x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

theorem squareBound (n : ℕ) (x : Fin n → ℝ) (j : Fin n) : x j ^ 2 ≤ energy n x :=
  Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)

theorem zeroSummand (n : ℕ) (x : Fin n → ℝ) (h : energy n x = 0) (j : Fin n) :
    x j ^ 2 = 0 :=
  le_antisymm (le_trans (squareBound n x j) (le_of_eq h)) (sq_nonneg (x j))

theorem zeroEntry (n : ℕ) (x : Fin n → ℝ) (h : energy n x = 0) (j : Fin n) :
    x j = 0 :=
  Iff.mp sq_eq_zero_iff (zeroSummand n x h j)

theorem allZero (n : ℕ) (x : Fin n → ℝ) (hx : ∀ j, x j = 0) : energy n x = 0 :=
  Finset.sum_eq_zero (fun i _ => Iff.mpr sq_eq_zero_iff (hx i))

theorem zeroIff (n : ℕ) (x : Fin n → ℝ) : energy n x = 0 ↔ ∀ j, x j = 0 :=
  ⟨zeroEntry n x, allZero n x⟩

theorem positiveAt (n : ℕ) (x : Fin n → ℝ) (j : Fin n) (hj : x j ≠ 0) :
    0 < energy n x :=
  lt_of_lt_of_le (sq_pos_of_ne_zero hj) (squareBound n x j)

theorem firstNonzero (n : ℕ) (x : Fin n → ℝ) (h : ∃ i, x i ≠ 0) :
    ∃ j, x j ≠ 0 ∧ ∀ i, x i ≠ 0 → ¬ i < j :=
  WellFounded.has_min wellFounded_lt (fun i => x i ≠ 0) h

theorem positiveOfSome (n : ℕ) (x : Fin n → ℝ) (h : ∃ i, x i ≠ 0) :
    0 < energy n x := by
  rcases firstNonzero n x h with ⟨j, found⟩
  exact positiveAt n x j found.left

theorem someOfPositive (n : ℕ) (x : Fin n → ℝ) (h : 0 < energy n x) :
    ∃ i, x i ≠ 0 :=
  Classical.byContradiction fun none =>
    ne_of_gt h (allZero n x fun i => not_ne_iff.mp (not_exists.mp none i))

theorem positiveIff (n : ℕ) (x : Fin n → ℝ) :
    0 < energy n x ↔ ∃ i, x i ≠ 0 :=
  ⟨someOfPositive n x, positiveOfSome n x⟩

theorem emptyEnergy (x : Fin 0 → ℝ) : energy 0 x = 0 :=
  Fin.sum_univ_zero (fun i => x i ^ 2)

theorem singleton (x : Fin 1 → ℝ) : energy 1 x = x ⟨0, of_decide_eq_true rfl⟩ ^ 2 :=
  Fin.sum_univ_one (fun i => x i ^ 2)

noncomputable def pulse : Fin 3 → ℝ := ![0, 1, 0]

theorem pulseStart : pulse ⟨0, of_decide_eq_true rfl⟩ = 0 := Eq.refl 0

theorem pulseEnd : pulse ⟨2, of_decide_eq_true rfl⟩ = 0 := Eq.refl 0

theorem pulsePositive : 0 < energy 3 pulse :=
  positiveAt 3 pulse ⟨1, of_decide_eq_true (Eq.refl true)⟩ one_ne_zero

theorem zeroRow : energy 1 (Function.const (Fin 1) 0) = 0 :=
  allZero 1 (Function.const (Fin 1) 0) (fun _ => Eq.refl 0)

theorem lengthDoesNotSuffice :
    ¬ (∀ n : ℕ, 0 < n → ∀ x : Fin n → ℝ, 0 < energy n x) :=
  fun positive => ne_of_gt (positive 1 zero_lt_one (Function.const (Fin 1) 0)) zeroRow

end Sample
