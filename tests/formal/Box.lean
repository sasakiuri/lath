import Mathlib.Data.Nat.Basic

namespace Examples

universe v

structure Box (A : Type v) where
  content : A

noncomputable def readBox (A : Type v) (y : Box A) : A := Box.rec (motive := fun _ => A) (fun z => z) y

theorem unpack (A : Type v) (x : A) : readBox A (Box.mk x) = x := rfl

end Examples
