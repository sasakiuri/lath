import Mathlib.Data.Nat.Basic

namespace Examples

def label : String := "ζ₀ \"term\" \\ -- #check"

theorem labelValue : label = "ζ₀ \"term\" \\ -- #check" :=
  Eq.refl "ζ₀ \"term\" \\ -- #check"

end Examples
