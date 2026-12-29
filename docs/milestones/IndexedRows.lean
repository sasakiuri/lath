import LeastSquares
import Fit.LossChange

/- Compare the independent recursive list reference with the finite
   calculations. Both choices of representation keep the row index. -/
namespace IndexedRows

noncomputable def rows (n : ℕ) (x y : Fin n → ℝ) : List (ℝ × ℝ) :=
  List.ofFn fun i => (x i, y i)

theorem rowCount (n : ℕ) (x y : Fin n → ℝ) : (rows n x y).length = n :=
  List.length_ofFn

theorem atPosition (n : ℕ) (x y : Fin n → ℝ) (i : Fin n) :
    (rows n x y).get (Fin.cast (rowCount n x y).symm i) = (x i, y i) :=
  List.get_ofFn _ _

noncomputable def inputs (data : List (ℝ × ℝ)) (i : Fin data.length) : ℝ := (data.get i).1
noncomputable def outputs (data : List (ℝ × ℝ)) (i : Fin data.length) : ℝ := (data.get i).2

theorem everyList (data : List (ℝ × ℝ)) :
    rows data.length (inputs data) (outputs data) = data :=
  List.ofFn_get data

theorem totalMap (f : ℝ → ℝ → ℝ) (data : List (ℝ × ℝ)) :
    LathRoadmap.total f data = (data.map fun p => f p.1 p.2).sum := by
  induction data with
  | nil => rfl
  | cons p data ih =>
    obtain ⟨x, y⟩ := p
    simp only [LathRoadmap.total, List.map_cons, List.sum_cons, ih]

theorem total (f : ℝ → ℝ → ℝ) (n : ℕ) (x y : Fin n → ℝ) :
    LathRoadmap.total f (rows n x y) = ∑ i, f (x i) (y i) := by
  change LathRoadmap.total f (List.ofFn fun i => (x i, y i)) = _
  rw [totalMap, List.map_ofFn, Fin.sum_ofFn]
  rfl

theorem energy (n : ℕ) (x y : Fin n → ℝ) :
    LathRoadmap.energy (rows n x y) = Sample.energy n x :=
  total (fun p _ => p ^ 2) n x y

theorem cross (n : ℕ) (x y : Fin n → ℝ) :
    LathRoadmap.cross (rows n x y) = Fit.cross n x y :=
  total (fun p q => p * q) n x y

theorem loss (n : ℕ) (x y : Fin n → ℝ) (t : ℝ) :
    LathRoadmap.loss (rows n x y) t = Fit.loss n x y t :=
  total (fun p q => (q - t * p) ^ 2) n x y

-- Transport the list proof to the indexed statement.
theorem fromList (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ) :
    Fit.loss n x y t - Fit.loss n x y a =
      (t - a) * ((t + a) * Sample.energy n x - 2 * Fit.cross n x y) := by
  have d := LathRoadmap.difference (rows n x y) t a
  rw [loss, loss, energy, cross] at d
  exact d

theorem fromListGap (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ)
    (h : a * Sample.energy n x = Fit.cross n x y) :
    Fit.loss n x y t - Fit.loss n x y a = Sample.energy n x * (t - a) ^ 2 := by
  have condition : a * LathRoadmap.energy (rows n x y) = LathRoadmap.cross (rows n x y) := by
    rw [energy, cross]
    exact h
  have d := LathRoadmap.gap (rows n x y) t a condition
  rw [loss, loss, energy] at d
  exact d

-- Transport the indexed proofs back to any supplied list, in its original order.
theorem toList (data : List (ℝ × ℝ)) (t a : ℝ) :
    LathRoadmap.loss data t - LathRoadmap.loss data a =
      (t - a) * ((t + a) * LathRoadmap.energy data - 2 * LathRoadmap.cross data) := by
  rw [← everyList data, loss, loss, energy, cross]
  exact Fit.difference _ _ _ t a

theorem toListGap (data : List (ℝ × ℝ)) (t a : ℝ)
    (h : a * LathRoadmap.energy data = LathRoadmap.cross data) :
    LathRoadmap.loss data t - LathRoadmap.loss data a = LathRoadmap.energy data * (t - a) ^ 2 := by
  rw [← everyList data, energy, cross] at h
  rw [← everyList data, loss, loss, energy]
  exact Fit.gap _ _ _ t a h

theorem repeated :
    rows 3 ![1, 2, 1] ![2, 1, 2] = [(1, 2), (2, 1), (1, 2)] := rfl

theorem empty (x y : Fin 0 → ℝ) : rows 0 x y = [] := rfl

end IndexedRows
