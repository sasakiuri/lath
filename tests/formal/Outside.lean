import Mathlib.Data.Set.Image

-- Two natural numbers can have different membership in the same set.
example : (1 : ℕ) ∈ ({1} : Set ℕ) ∧ (2 : ℕ) ∉ ({1} : Set ℕ) :=
  ⟨rfl, by decide⟩

-- The identity maps 2 to 2, but 2 cannot witness membership in this image.
example : (2 : ℕ) ∉ id '' ({1} : Set ℕ) := by
  rintro ⟨x, hx, e⟩
  have one : x = 1 := hx
  have two : x = 2 := e
  exact (by decide : (1 : ℕ) ≠ 2) (one.symm.trans two)
