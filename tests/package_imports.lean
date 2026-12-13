import Lean

/- Enumerate the two fixed worker imports and the elaborator on a provisioned
   host. Read module metadata without finalizing an environment or running
   package initializers. The project being checked supplies no search roots. -/
open Lean

def main (args : List String) : IO Unit := do
  searchPathRef.set (args.map System.FilePath.mk)
  let (_, state) ← ImportStateM.run (importModulesCore #[
    {module := `Lean}, {module := `backends.lean.Search},
    {module := `Mathlib.Data.Real.Basic}])
  for name in state.moduleNames do
    IO.println (← findOLean name)
