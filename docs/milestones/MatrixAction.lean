import Coordinates.Vectors

namespace Rectangular

open Coordinates

noncomputable def act (m n : ℕ) (A : Fin m → Fin n → ℝ) (u : Fin n → ℝ) :
    Fin m → ℝ :=
  fun i => ∑ j, A i j * u j

noncomputable def transpose (m n : ℕ) (A : Fin m → Fin n → ℝ) :
    Fin n → Fin m → ℝ :=
  fun j i => A i j

theorem rowDot (m n : ℕ) (A : Fin m → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin m) :
    act m n A u i = dot n (A i) u :=
  Eq.refl (dot n (A i) u)

theorem column (m n : ℕ) (A : Fin m → Fin n → ℝ) (j : Fin n) (i : Fin m) :
    transpose m n A j i = A i j :=
  Eq.refl (A i j)

theorem twice (m n : ℕ) (A : Fin m → Fin n → ℝ) :
    transpose n m (transpose m n A) = A :=
  Eq.refl A

theorem expandRows (m n : ℕ) (A : Fin m → Fin n → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    dot m (act m n A u) v = ∑ i, ∑ j, A i j * u j * v i :=
  Finset.sum_congr (Eq.refl Finset.univ)
    (fun i _ => Finset.sum_mul Finset.univ (fun j => A i j * u j) (v i))

theorem rearrange (a b c : ℝ) : a * b * c = b * (a * c) :=
  Eq.trans (congrArg (fun d => d * c) (mul_comm a b)) (mul_assoc b a c)

theorem collectColumns (m n : ℕ) (A : Fin m → Fin n → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (∑ j, ∑ i, A i j * u j * v i) = dot n u (act n m (transpose m n A) v) :=
  Finset.sum_congr (Eq.refl Finset.univ) (fun j _ => Eq.trans
    (Finset.sum_congr (Eq.refl Finset.univ) (fun i _ => rearrange (A i j) (u j) (v i)))
    (Eq.symm (Finset.mul_sum Finset.univ (fun i => A i j * v i) (u j))))

theorem transposeDot (m n : ℕ) (A : Fin m → Fin n → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    dot m (act m n A u) v = dot n u (act n m (transpose m n A) v) := by
  calc
    dot m (act m n A u) v = ∑ i, ∑ j, A i j * u j * v i :=
      expandRows m n A u v
    _ = ∑ j, ∑ i, A i j * u j * v i := Finset.sum_comm
    _ = dot n u (act n m (transpose m n A) v) := collectColumns m n A u v

theorem noRows (n : ℕ) (A : Fin 0 → Fin n → ℝ) (u : Fin n → ℝ) :
    act 0 n A u = zeros 0 :=
  sameEmpty (act 0 n A u) (zeros 0)

theorem noColumns (m : ℕ) (A : Fin m → Fin 0 → ℝ) (u : Fin 0 → ℝ) :
    act m 0 A u = zeros m :=
  funext (fun i => dotEmpty (A i) u)

end Rectangular
