import Init.Data.Function

-- The constant zero map and the identity agree at zero and differ at one.
example : ¬ (∀ (f g : Nat → Nat) (n : Nat), f n = g n → f = g) := by
  intro all
  have equal := all (fun _ => 0) id 0 rfl
  have bad : 0 = 1 := congrFun equal 1
  exact Nat.zero_ne_one bad
