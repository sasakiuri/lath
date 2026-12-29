import Mathlib.Algebra.BigOperators.Fin

namespace Indexed

theorem splitLast (n : ℕ) (f : Fin (n + 1) → ℕ) :
    (∑ i : Fin (n + 1), f i) = (∑ j : Fin n, f j.castSucc) + f (Fin.last n) :=
  Fin.sum_univ_castSucc f

theorem addSums (n : ℕ) (f g : Fin n → ℤ) :
    (∑ i, (f i + g i)) = (∑ i, f i) + ∑ i, g i :=
  Finset.sum_add_distrib

theorem subtractSums (n : ℕ) (f g : Fin n → ℤ) :
    (∑ i, (f i - g i)) = (∑ i, f i) - ∑ i, g i :=
  Finset.sum_sub_distrib

theorem extract (n : ℕ) (a : ℤ) (f : Fin n → ℤ) :
    (∑ i, a * f i) = a * ∑ i, f i :=
  Eq.symm (Finset.mul_sum Finset.univ f a)

theorem nextSquare (n : ℕ) : n * n + (2 * n + 1) = (n + 1) * (n + 1) := by
  calc
    n * n + (2 * n + 1) = n * n + (n + n + 1) := congrArg (fun t => n * n + (t + 1)) (Nat.two_mul n)
    _ = n * n + (n + (n + 1)) := congrArg (fun t => n * n + t) (Nat.add_assoc n n 1)
    _ = n * n + n + (n + 1) := Eq.symm (Nat.add_assoc (n * n) n (n + 1))
    _ = n * (n + 1) + (n + 1) := congrArg (fun t => t + (n + 1)) (Eq.symm (Nat.mul_succ n n))
    _ = (n + 1) * (n + 1) := Eq.symm (Nat.succ_mul n (n + 1))

theorem sumOdds (n : ℕ) : (∑ i : Fin n, (2 * i.val + 1)) = n * n := by
  induction n using Nat.rec
  case zero =>
    exact Fin.sum_univ_zero (fun i => 2 * i.val + 1)
  case succ k prior =>
    calc
      (∑ i : Fin (k + 1), (2 * i.val + 1))
          = (∑ i : Fin k, (2 * i.val + 1)) + (2 * k + 1) := splitLast k (fun i => 2 * i.val + 1)
      _ = k * k + (2 * k + 1) := congrArg (fun s => s + (2 * k + 1)) prior
      _ = (k + 1) * (k + 1) := nextSquare k

theorem emptyOdds : (∑ i : Fin 0, (2 * i.val + 1)) = 0 := sumOdds 0

theorem rearrangement (n : ℕ) (p : Fin n → Fin n) (bijective : Function.Bijective p)
    (f : Fin n → ℕ) : (∑ i, f (p i)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.ofBijective p bijective) f

noncomputable def reverseThree : Fin 3 → Fin 3 := Fin.rev
noncomputable def xs : Fin 3 → ℕ := ![1, 2, 1]
noncomputable def ys : Fin 3 → ℕ := ![2, 1, 2]

theorem reversesPositions : Function.Bijective reverseThree :=
  Function.Involutive.bijective Fin.rev_involutive

theorem reversedEnergy : (∑ i, xs (reverseThree i) * xs (reverseThree i)) = 6 := by
  calc
    (∑ i, xs (reverseThree i) * xs (reverseThree i)) = ∑ i, xs i * xs i :=
      rearrangement 3 reverseThree reversesPositions (fun i => xs i * xs i)
    _ = 6 := Fin.sum_univ_three (fun i => xs i * xs i)

theorem reversedCross : (∑ i, xs (reverseThree i) * ys (reverseThree i)) = 6 := by
  calc
    (∑ i, xs (reverseThree i) * ys (reverseThree i)) = ∑ i, xs i * ys i :=
      rearrangement 3 reverseThree reversesPositions (fun i => xs i * ys i)
    _ = 6 := Fin.sum_univ_three (fun i => xs i * ys i)

end Indexed
