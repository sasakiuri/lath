import Rectangular.MatrixAction
import MatrixArithmetic

namespace Rectangular

open Coordinates

noncomputable def upperRow : Fin 3 → ℝ := ![1, 2, 0]
noncomputable def lowerRow : Fin 3 → ℝ := ![0, 1, 3]
noncomputable def table : Fin 2 → Fin 3 → ℝ := ![upperRow, lowerRow]
noncomputable def vector : Fin 3 → ℝ := ![1, 0, 2]
noncomputable def weights : Fin 2 → ℝ := ![2, 1]
noncomputable def byRows : Fin 2 → ℝ := act 2 3 table vector
noncomputable def swapped : Fin 3 → Fin 2 → ℝ := transpose 2 3 table
noncomputable def byColumns : Fin 3 → ℝ := act 3 2 swapped weights

theorem upperValue : byRows ⟨0, of_decide_eq_true rfl⟩ = 1 :=
  Eq.trans (Fin.sum_univ_three (fun j => upperRow j * vector j)) firstRowValue

theorem lowerValue : byRows ⟨1, of_decide_eq_true rfl⟩ = 6 :=
  Eq.trans (Fin.sum_univ_three (fun j => lowerRow j * vector j)) secondRowValue

theorem leftValue : byColumns ⟨0, of_decide_eq_true rfl⟩ = 2 :=
  Eq.trans (Fin.sum_univ_two
    (fun i => table i ⟨0, of_decide_eq_true (Eq.refl true)⟩ * weights i)) firstColumnValue

theorem middleValue : byColumns ⟨1, of_decide_eq_true rfl⟩ = 5 :=
  Eq.trans (Fin.sum_univ_two
    (fun i => table i ⟨1, of_decide_eq_true (Eq.refl true)⟩ * weights i)) secondColumnValue

theorem rightValue : byColumns ⟨2, of_decide_eq_true rfl⟩ = 3 :=
  Eq.trans (Fin.sum_univ_two
    (fun i => table i ⟨2, of_decide_eq_true (Eq.refl true)⟩ * weights i)) thirdColumnValue

theorem rowTotal : dot 2 byRows weights = 8 := by
  calc
    dot 2 byRows weights =
        byRows ⟨0, of_decide_eq_true rfl⟩ * 2 + byRows ⟨1, of_decide_eq_true rfl⟩ * 1 :=
      Fin.sum_univ_two (fun i => byRows i * weights i)
    _ = 1 * 2 + 6 * 1 := congrArg₂ (fun a b => a * 2 + b * 1) upperValue lowerValue
    _ = 8 := rowProduct

theorem columnTotal : dot 3 vector byColumns = 8 := by
  calc
    dot 3 vector byColumns =
        1 * byColumns ⟨0, of_decide_eq_true rfl⟩ + 0 * byColumns ⟨1, of_decide_eq_true rfl⟩ +
          2 * byColumns ⟨2, of_decide_eq_true rfl⟩ :=
      Fin.sum_univ_three (fun j => vector j * byColumns j)
    _ = 1 * 2 + 0 * 5 + 2 * 3 :=
      congrArg₂ (fun a b => a + 2 * b)
        (congrArg₂ (fun a b => 1 * a + 0 * b) leftValue middleValue) rightValue
    _ = 8 := columnProduct

theorem checkTranspose : dot 2 byRows weights = dot 3 vector byColumns :=
  transposeDot 2 3 table vector weights

end Rectangular
