import Lean
import docs.milestones.LeanParity
import Mathlib.Logic.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/- Public comparison fixture. Inspect imports only. Neither this script nor
   Lean's pretty printer supplies terms to the Lath proof checker. -/
namespace Lath.Parity
section
open Lean

private def row (out : IO.FS.Handle) (fields : List String) : IO Unit :=
  out.putStrLn (toJson fields).compress

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiomInfo"
  | .defnInfo _ => "defnInfo"
  | .thmInfo _ => "thmInfo"
  | .opaqueInfo _ => "opaqueInfo"
  | .quotInfo _ => "quotInfo"
  | .inductInfo _ => "inductInfo"
  | .ctorInfo _ => "ctorInfo"
  | .recInfo _ => "recInfo"

private def origin (env : Environment) (name : Name) : String :=
  match env.getModuleIdxFor? name with
  | some idx => toString env.header.moduleNames[idx.toNat]!
  | none => ""

private def declarations (out : IO.FS.Handle) (env : Environment) : IO Unit := do
  for m in env.header.moduleNames, data in env.header.moduleData do
    let path ← findOLean m
    row out ("module" :: toString m :: toString data.constants.size :: path.toString ::
      (data.imports.toList.map fun i => toString i.module))
    unless data.constants.size == data.constNames.size do
      throw (IO.userError s!"Inconsistent constant count in {m}")
    for info in data.constants, name in data.constNames do
      unless name == info.name do
        throw (IO.userError s!"Inconsistent constant name in {m}")
      if origin env name != toString m then
        -- Lean.Environment.finalizeImport allows the same theorem from
        -- multiple modules only at the identical signature and group.
        let some (.thmInfo previous) := env.find? name
          | throw (IO.userError s!"Repeated non-theorem {name}")
        let .thmInfo next := info
          | throw (IO.userError s!"Mismatched kind for {name}")
        unless previous.type == next.type && previous.levelParams == next.levelParams &&
            previous.all == next.all do
          throw (IO.userError s!"Conflicting imported theorem {name}")
        row out ["shared", toString m, toString name, origin env name]
      else
        row out ["stored", toString m, toString name, kind info]
  for (name, info) in env.constants do
    let m := origin env name
    -- The reporting code elaborated in the current file has no import index.
    if !m.isEmpty then
      row out ["loaded", m, toString name, kind info]

private def categories (out : IO.FS.Handle) (label : String)
    (table : Parser.ParserCategories) (env : Environment) : IO Unit := do
  for (cat, data) in table.toList do
    for (name, _) in data.kinds.toList do
      row out [label, toString cat, toString name, origin env name]

private def syntaxEntries (out : IO.FS.Handle) (env : Environment) : IO Unit := do
  let ext := Parser.parserExtension
  -- Imported registrations are independent of the live parsing tables.
  categories out "builtin" (← Parser.builtinParserCategoriesRef.get) env
  for i in [:env.header.moduleNames.size] do
    for entry in ext.ext.getModuleEntries env i do
      let (ns, val) := match entry with
        | .global val => ("", val)
        | .scoped ns val => (toString ns, val)
      if let .parser cat name _ := val then
        row out ["registered", toString cat, toString name, origin env name, ns,
          toString env.header.moduleNames[i]!]
  categories out "active" (ext.getState env).categories env
  for (ns, entries) in (ext.ext.getState env).scopedEntries.map.toList do
    for val in entries do
      if let .parser cat name _ _ _ := val then
        row out ["scoped", toString cat, toString name, origin env name, toString ns]
    let opened := ext.activateScoped env ns
    for val in entries do
      if let .parser cat name _ _ _ := val then
        let some entry := (ext.getState opened).categories.find? cat
          | throw (IO.userError s!"No such parser category {cat}")
        unless entry.kinds.contains name do
          throw (IO.userError s!"Missing parser {name} in {ns}")

end

-- Inspect global syntax outside the section that opened the Lean namespace.
run_cmd do
  let some path ← IO.getEnv "LATH_PARITY_INVENTORY"
    | throwError "set LATH_PARITY_INVENTORY to the observation file"
  let out ← IO.FS.Handle.mk path .write
  for name in [``Lean.Declaration, ``Lean.ConstantInfo, ``Lean.Expr, ``Lean.Level] do
    for ctor in (← Lean.getConstInfoInduct name).ctors do
      row out ["constructor", toString name, toString ctor]
  for (method, _) in (← Lean.Server.requestHandlers.get).toList do
    row out ["request", method]
  for (method, _) in (← Lean.Server.statefulRequestHandlers.get).toList do
    row out ["stateful", method]
  for (method, _) in (← Lean.Server.builtinRpcProcedures.get).toList do
    row out ["rpc", toString method]
  syntaxEntries out (← Lean.getEnv)
  declarations out (← Lean.getEnv)
  row out ["end"]
  out.flush

end Lath.Parity
