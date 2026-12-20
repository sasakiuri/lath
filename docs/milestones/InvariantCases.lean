import Mathlib.Data.Real.Basic

-- A propositional consequence for one fixed subspace, with no analytic assumptions hidden.
theorem invariantCases (Closed Invariant AtBottom AtTop : Prop)
    (extremes : Closed → Invariant → AtBottom ∨ AtTop)
    (closed : Closed) (nonzero : ¬AtBottom) (proper : ¬AtTop)
    (stable : Invariant) : False :=
  Or.elim (extremes closed stable) nonzero proper
