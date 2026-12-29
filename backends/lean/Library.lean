import Lean

open Lean Meta

/-!
Only the library query compiler supplies terms to this adapter. Each
input defines a proposition over its local telescope. No proof body or
project command is imported from a manuscript.
-/

namespace Lath.Library

private def catalog : Array Name := #[`Function.mt, `Set.mem_of_mem_of_subset, `inv_unique, `mul_left_comm]

private def showTerm (t : Expr) : MetaM String := do
  return (← ppExpr (← instantiateMVars t)).pretty

private def location (span : DeclarationRange) : Json :=
  let point (pos : Position) (col : Nat) :=
    Json.mkObj [("line", toJson (pos.line - 1)), ("character", toJson col)]
  Json.mkObj [("start", point span.pos span.charUtf16), ("end", point span.endPos span.endCharUtf16)]

private def binder (x : Expr) (i : Nat) : MetaM Json := do
  let d ← x.fvarId!.getDecl
  let label := if d.userName.hasMacroScopes then none else some d.userName.toString
  let kind := match d.binderInfo with
    | .implicit => "implicit"
    | .strictImplicit => "strictImplicit"
    | .instImplicit => "instance"
    | .default => "explicit"
  return Json.mkObj [("index", toJson i), ("name", toJson label),
    ("kind", toJson kind), ("type", toJson (← showTerm d.type)),
    ("premise", toJson (← isProp d.type))]

private def binders (xs : Array Expr) : MetaM (Array Json) := do
  let mut rows := #[]
  for x in xs, i in [:xs.size] do
    rows := rows.push (← binder x i)
  return rows

private def signature (name : Name) : MetaM (Json × Name) := do
  let env ← getEnv
  let info ← getConstInfo name
  unless info.isTheorem do throwError "expected a theorem"
  let some mod := env.getModuleIdxFor? name | throwError "missing theorem module"
  let some loc ← findDeclarationRanges? name | throwError "missing theorem location"
  forallTelescope info.type fun xs t => do
    let some head := t.getAppFn.constName? | throwError "missing conclusion head"
    let row := Json.mkObj [("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[mod.toNat]!.toString),
      ("range", location loc.range), ("selection", location loc.selectionRange),
      ("universes", toJson (info.levelParams.map Name.toString)),
      ("type", toJson (← showTerm info.type)), ("binders", toJson (← binders xs)),
      ("conclusion", toJson (← showTerm t)), ("head", toJson head.toString)]
    return (row, head)

/-- Unify the conclusion first. Only local assumptions can discharge
    the remaining proof arguments. Never leak assignments between trials. -/
private def attempt (xs : Array Expr) (target : Expr) (name : Name) :
    MetaM (Option (Bool × Json)) := withoutModifyingState do
  let goal ← mkFreshExprSyntheticOpaqueMVar target
  let subgoals ← try
    goal.mvarId!.applyConst name
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return none
  for sub in subgoals do
    unless ← sub.isAssigned do
      if ← isProp (← sub.getType) then discard <| sub.assumptionCore
  let term ← instantiateMVars goal
  let args := term.getAppArgs
  let fn := term.getAppFn
  unless fn.isConstOf name do return none
  let mut ty ← inferType fn
  let mut values := #[]
  let mut remaining := #[]
  for arg in args, i in [:args.size] do
    let .forallE _ dom body kind := ty | return none
    if kind.isInstImplicit then
      if arg.isFVar && !(← arg.fvarId!.getDecl).binderInfo.isInstImplicit then return none
      let some inst ← synthInstance? dom | return none
      unless !arg.hasMVar && (← isDefEq arg inst) do return none
    let value ← if arg.hasMVar then pure none else some <$> showTerm arg
    if value.isNone then remaining := remaining.push i
    let origin := xs.finIdxOf? arg |>.map Fin.val
    values := values.push (Json.mkObj [("index", toJson i), ("value", toJson value),
      ("type", toJson (← showTerm dom)), ("local", toJson origin)])
    ty := body.instantiate1 arg
  let solved := !term.hasMVar && !term.hasSorry
  let mut proof := none
  if solved then
    check term
    unless ← isDefEq (← inferType term) target do return none
    proof := some (← showTerm term)
  return some (solved, Json.mkObj [("name", toJson name.toString),
    ("universes", toJson (fn.constLevels!.map toString)), ("arguments", toJson values),
    ("remaining", toJson remaining), ("term", toJson proof), ("metaChecked", toJson solved),
    ("verified", toJson false)])

private def lookup (queries : Array Name) (budget : Nat) : MetaM Json := do
  let index ← catalog.mapM signature
  let mut answers := #[]
  for q in queries do
    let .defnInfo decl ← getConstInfo q | throwError "invalid query"
    let answer ← lambdaTelescope decl.value fun xs t => do
      unless ← isProp t do throwError "expected a proposition"
      let mut done := #[]
      let mut partials := #[]
      let mut work := 0
      -- A general predicate can represent other propositions by reduction.
      -- Keep set membership queries distinct from equality and negation.
      for n in catalog, (_, head) in index do
        if work >= budget then break
        work := work + 1
        unless t.getAppFn.isConstOf head do continue
        let some (solved, row) ← attempt xs t n | continue
        if solved then done := done.push row else partials := partials.push row
      return Json.mkObj [("target", toJson (← showTerm t)), ("context", toJson (← binders xs)),
        ("work", toJson work), ("exhausted", toJson (decide (work < catalog.size))),
        ("candidates", toJson (done ++ partials))]
    answers := answers.push answer
  let report := Json.mkObj [("index", toJson (index.map Prod.fst)), ("goals", toJson answers)]
  return report

open Lean.Elab

private def opts : Options :=
  ({} : Options).setBool `autoImplicit false |>.setBool `Elab.async false
    |>.setBool `linter.unusedVariables false |>.setNat `maxHeartbeats 800000

private def invalid (message : String) : Json :=
  Json.mkObj [("rejected", toJson message)]

-- Arrow notation generates a fresh auxiliary binder when elaborated
-- again. Keep every written name and every binder annotation intact.
private def stableSignature (input : Expr) : CoreM Expr :=
  Core.transform input (post := fun e => do
    if let .forallE n t b bi := e then
      if n.hasMacroScopes then return .done (.forallE (.num n.eraseMacroScopes 0) t b bi)
    return .done e)

/-- Compare the entire original proposition (including binder names,
    kinds and levels) with the exported theorem. Report the actual
    application in terms of the original telescope indices. -/
private def application (expected : DefinitionVal) (name : Name) : MetaM Json := do
  let .thmInfo info ← getConstInfo name | throwError "expected a theorem"
  let statement ← lambdaTelescope expected.value fun xs t => mkForallFVars xs t
  unless info.levelParams == expected.levelParams &&
      Expr.equal (← stableSignature info.type) (← stableSignature statement) do
    return invalid "Changed theorem signature"
  unless !info.value.hasSorry && !info.value.hasMVar do return invalid "Incomplete proof"
  lambdaTelescope info.value fun xs term => do
    let head := term.getAppFn
    let some cited := head.constName? | return invalid "Expected a direct application"
    unless catalog.contains cited do return invalid "Unknown citation"
    let mut indices := #[]
    for arg in term.getAppArgs do
      let some i := xs.finIdxOf? arg | return invalid "Non-local citation argument"
      indices := indices.push i.val
    return Json.mkObj [("name", toJson name.toString), ("citation", toJson cited.toString),
      ("locals", toJson indices), ("universes", toJson (head.constLevels!.map toString))]

private def replay (base goals : Environment) (code : String) (names : Array String) :
    IO Json := do
  let ctx := Parser.mkInputContext code "<citations>"
  let (_, parser, msgs) ← Parser.parseHeader ctx
  let mut pos := parser
  let mut seen := 0
  repeat
    let (cmd, next, messages) := Parser.parseCommand ctx {env := base, options := opts} pos {}
    if messages.hasErrors then return invalid "Invalid citation syntax"
    if cmd.isOfKind ``Parser.Command.eoi then break
    if cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.theorem then
      seen := seen + 1
    else unless #[``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end,
                  ``Parser.Command.universe, ``Parser.Command.set_option].contains cmd.getKind do
      return invalid "Unexpected citation command"
    pos := next
  unless seen == names.size do return invalid "Changed number of proofs"
  let state ← IO.processCommands ctx parser (Command.mkState base msgs opts)
  for m in state.commandState.messages.toList do
    if m.severity == .error || m.data.kind == `hasSorry then
      return invalid (← m.data.toString)
  let env := state.commandState.env
  let mut checked := #[]
  for name in names, i in [:names.size] do
    let some (.defnInfo query) := goals.find? (Name.str `LathQuery s!"q{i}")
      | return invalid "Missing original goal"
    if base.contains name.toName then return invalid "Expected a new theorem"
    let (result, _, _) ← (application query name.toName).toIO
      {fileName := "<citations>", fileMap := ctx.fileMap, options := opts} {env}
    if result.getObjVal? "rejected" |>.isOk then return result
    checked := checked.push result
  return Json.mkObj [("replayed", toJson checked)]

/-- The caller lowers only the proposition signatures. No proof holes
    are filled. Reject all commands other than universes and definitions. -/
private def inspect (base : Environment) (code : String) (count budget : Nat) (proof? : Option (String × Array String)) : IO Json := do
  let ctx := Parser.mkInputContext code "<library>"
  let (header, parser, msgs) ← Parser.parseHeader ctx
  if msgs.hasErrors || (headerToImports header).map (·.module) != #[`Init] then
    return invalid "Unexpected header"
  let mut pos := parser
  let mut seen := 0
  repeat
    let (cmd, next, messages) := Parser.parseCommand ctx {env := base, options := opts} pos {}
    if messages.hasErrors then return invalid "Invalid goal syntax"
    if cmd.isOfKind ``Parser.Command.eoi then break
    if cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.definition then
      seen := seen + 1
    else unless cmd.isOfKind ``Parser.Command.universe do return invalid "Unexpected command"
    pos := next
  unless count == seen && count > 0 && count <= 32 && budget <= 4096 do
    return invalid "Invalid goal count or budget"
  let state ← IO.processCommands ctx parser (Command.mkState base msgs opts)
  for m in state.commandState.messages.toList do
    if m.severity == .error || m.data.kind == `hasSorry then
      return invalid (← m.data.toString)
  let env := state.commandState.env
  if let some (code, names) := proof? then
    unless count == names.size do return invalid "Unexpected theorem count"
    return ← replay base env code names
  let queries := (Array.range count).map fun i => Name.str `LathQuery s!"q{i}"
  let (result, _, _) ← (lookup queries budget).toIO
    {fileName := "<library>", fileMap := ctx.fileMap, options := opts} {env}
  return result

/-- Private one-request peer for the Rust preview. Receives a bounded
    compiler-generated frame, never a project path or a Lean manuscript. -/
unsafe def run : IO Unit := do
  let line ← (← IO.getStdin).getLine
  unless line.endsWith "\n" && line.utf8ByteSize <= 1048576 do return
  let .ok req := Json.parse line | return
  let .ok id := req.getObjValAs? Nat "id" | return
  let .ok code := req.getObjValAs? String "code" | return
  let .ok count := req.getObjValAs? Nat "count" | return
  let .ok budget := req.getObjValAs? Nat "budget" | return
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let approved := #[`Mathlib.Logic.Basic, `Mathlib.Data.Set.Basic, `Mathlib.Algebra.Group.Basic]
  let mut imports := approved.map fun module => ({module} : Import)
  let mut proof? := none
  if let .ok body := req.getObjValAs? String "proof" then
    let .ok names := req.getObjValAs? (Array String) "names" | return
    let (header, _, msgs) ← Parser.parseHeader (Parser.mkInputContext body "<citations>")
    imports := headerToImports header
    if msgs.hasErrors || !imports.all (fun i => i.module == `Init || approved.contains i.module) then
      return
    proof? := some (body, names)
  let base ← importModules imports opts (trustLevel := 0) (loadExts := true)
  let result ← inspect (base.setMainModule `LathQuery) code count budget proof?
  let reply := Json.mkObj [("id", toJson id), ("version", toJson 2), ("result", result)]
  IO.println reply.compress

end Lath.Library

unsafe def main : IO Unit := Lath.Library.run
