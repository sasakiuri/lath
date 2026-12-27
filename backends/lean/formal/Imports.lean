import Lean.Elab.ParseImportsFast

/- Read the import headers of pinned project sources without evaluating
   their commands or loading any project object. Preserve import order. -/
open Lean

def main (files : List String) : IO Unit := do
  for file in files do
    let header ← Lean.parseImports' (← IO.FS.readFile file) file
    IO.println (toJson (file, header.imports.map (·.module.toString))).compress
