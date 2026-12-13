import Lean
import backends.lean.Search

/-!
Lean 4.19 adapter for the Lath verifier. This worker is a local child process
for the compiler's restricted source language, not a sandbox for arbitrary Lean.
The imported environment is immutable. Every request has its own command state.
-/

open Lean Elab

namespace Lath.Worker

private def opts : Options :=
  ({} : Options).setBool `autoImplicit false |>.setBool `Elab.async false

private structure Params where
  code : String
  names : Array String
  expand? : Option (Array String)
  search? : Option (Array String)
  budget? : Option Nat
  deriving FromJson

private def diagnostic (severity message : String) (line column : Nat) : Json :=
  Json.mkObj [("severity", toJson severity), ("message", toJson message),
              ("line", toJson line), ("column", toJson column)]

private def failure (status message : String) (line := 1) (column := 1) : Json :=
  Json.mkObj [("status", toJson status),
              ("diagnostics", .arr #[diagnostic "error" message line column])]

private def levelData : Level → Json
  | .zero => .str "zero"
  | .succ n => Json.mkObj [("succ", levelData n)]
  | .max l r => Json.mkObj [("max", .arr #[levelData l, levelData r])]
  | .imax l r => Json.mkObj [("imax", .arr #[levelData l, levelData r])]
  | .param n => Json.mkObj [("param", toJson n.toString)]
  | .mvar id => Json.mkObj [("mvar", toJson id.name.toString)]

-- Share repeated subexpressions instead of copying large typeclass instances.
-- Bound variables use de Bruijn indices; binder names are display hints.
private structure Dag where
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]

private partial def node (e : Expr) : StateM Dag Nat := do
  if let some i := (← get).ids[ExprStructEq.mk e]? then return i
  let obj (kind : String) fields := Json.mkObj (("kind", toJson kind) :: fields)
  let data ← match e with
    | .bvar i => pure <| obj "bvar" [("index", toJson i)]
    | .fvar id => pure <| obj "fvar" [("id", toJson id.name.toString)]
    | .mvar id => pure <| obj "mvar" [("id", toJson id.name.toString)]
    | .sort level => pure <| obj "sort" [("level", levelData level)]
    | .const n ls => pure <| obj "const" [("name", toJson n.toString), ("levels", toJson (ls.map levelData))]
    | .app f a => pure <| obj "app" [("function", toJson (← node f)), ("argument", toJson (← node a))]
    | .lam n t b bi | .forallE n t b bi =>
      pure <| obj (if e.isLambda then "lambda" else "forall")
        [("name", toJson n.toString), ("binderInfo", toJson (reprStr bi)),
         ("domain", toJson (← node t)), ("body", toJson (← node b))]
    | .letE n t v b nd =>
      pure <| obj "let" [("name", toJson n.toString), ("type", toJson (← node t)),
        ("value", toJson (← node v)), ("body", toJson (← node b)), ("nonDependent", toJson nd)]
    | .lit (.natVal n) => pure <| obj "nat" [("value", toJson (toString n))]
    | .lit (.strVal s) => pure <| obj "string" [("value", toJson s)]
    | .mdata _ b => return ← node b
    | .proj n i b => pure <| obj "proj" [("name", toJson n.toString), ("index", toJson i),
                                         ("structure", toJson (← node b))]
  let i := (← get).nodes.size
  modify fun s => {ids := s.ids.insert ⟨e⟩ i, nodes := s.nodes.push data}
  return i

private def coreExpr (e : Expr) : Json :=
  let (root, graph) := (node e).run {}
  Json.mkObj [("root", toJson root), ("nodes", .arr graph.nodes)]

private def explicitText (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.explicit true |>.setBool `pp.notation false
      |>.setBool `pp.proofs true |>.setBool `pp.deepTerms true |>.setNat `pp.maxSteps 100000) do
    return (← Meta.ppExpr e).pretty

private def audit (params : Params) : MetaM (Json × Nat) := do
  let env ← getEnv
  let mut declarations := #[]
  let mut expansions := Json.mkObj []
  let mut axioms := Json.mkObj []
  let mut unapproved := Json.mkObj []
  let mut status := "accepted"
  for name in params.names do
    let n := name.toName
    let some info := env.checked.get.find? n
      | return (failure "audit_failed" s!"Missing declaration {name}", 0)
    if (env.getModuleIdxFor? n).isSome || info.isUnsafe || info.isPartial then
      return (failure "audit_failed" s!"Expected a local, safe declaration {name}", 0)
    let some body := info.value?
      | return (failure "audit_failed" s!"No body for {name}", 0)
    let used := ((← collectAxioms n).map (·.toString)).qsort (· < ·)
    let extra := used.filter fun a => !#["propext", "Classical.choice", "Quot.sound"].contains a
    if !extra.isEmpty || body.hasSorry || info.type.hasSorry then status := "audit_failed"
    axioms := axioms.setObjVal! name (toJson used)
    unapproved := unapproved.setObjVal! name (toJson extra)
    let deps := ((info.type.getUsedConstants ++ body.getUsedConstants).toList.eraseDups
                 |>.map (·.toString) |>.toArray).qsort (· < ·)
    let kind := if info.isTheorem then "theorem" else "def"
    let mut decl := Json.mkObj [
      ("name", toJson name), ("kind", toJson kind),
      ("type", toJson (← Meta.ppExpr info.type).pretty), ("typeExpr", coreExpr info.type),
      ("dependencies", toJson deps), ("levelParams", toJson (info.levelParams.map (·.toString)))]
    if (params.expand?.getD #[]).contains name then
      let expansion := s!"{kind} {name} : {← explicitText info.type} :=\n{← explicitText body}"
      if expansion.contains '⋯' then
        return (failure "audit_failed" s!"Truncated expansion for {name}", 0)
      expansions := expansions.setObjVal! name (toJson expansion)
      decl := decl.setObjVal! "bodyExpr" (coreExpr body)
    declarations := declarations.push decl
  let start ← IO.monoNanosNow
  let mut search := Json.mkObj []
  -- Each declaration has one budget, even when a client repeats its name.
  for name in (params.search?.getD #[]).toList.eraseDups do
    let candidate ← searchDeclaration name.toName (params.budget?.getD 32)
    search := search.setObjVal! name candidate
  return (Json.mkObj [
    ("status", toJson status), ("axioms", axioms), ("unapproved", unapproved),
    ("declarations", .arr declarations), ("expansions", expansions), ("search", search)],
    (← IO.monoNanosNow) - start)

-- The trusted front end emits only declarations and independent examples.
-- Reject directives or early end-of-input commands before running elaborators.
-- Keep Lean's ordinary frontend for kernel checking and message collection.
private def checkCommands (base : Environment) (ctx : Parser.InputContext)
    (first : Parser.ModuleParserState) : IO (Option Json) := do
  let mut pos := first
  repeat
    let (cmd, next, messages) := Parser.parseCommand ctx {env := base, options := opts} pos {}
    for m in messages.toList do
      if m.severity == .error then
        return some (failure "rejected" (← m.data.toString) m.pos.line (m.pos.column + 1))
    if cmd.isOfKind ``Parser.Command.eoi then return none
    let decl := cmd.isOfKind ``Parser.Command.declaration &&
      #[``Parser.Command.theorem, ``Parser.Command.definition, ``Parser.Command.example].contains cmd[1].getKind
    unless decl || cmd.isOfKind `lemma do
      let p := ctx.fileMap.toPosition (cmd.getPos?.getD pos.pos)
      return some (failure "rejected" "Expected a theorem, definition or example" p.line (p.column + 1))
    pos := next
  return none

-- Lean may lift a proof inside a definition (for example, a numeral instance)
-- into a separate theorem. Its parent must actually use it, so collectAxioms on
-- the parent covers the lifted proof. Reject all other unrequested declarations.
private def liftedProof (env : Environment) (names : Array String) (n : Name) : Bool := Id.run do
  let .str parent suffix := n | return false
  unless names.contains parent.toString && suffix.startsWith "_proof_" &&
      (suffix.drop 7).toNat?.isSome do return false
  let some info := env.checked.get.find? n | return false
  let some owner := env.checked.get.find? parent | return false
  let some proof := info.value? | return false
  let some body := owner.value? | return false
  return info.isTheorem && !info.isUnsafe && !proof.hasSorry &&
    body.getUsedConstants.contains n

private def verify (base : Environment) (params : Params) : IO Json := do
  let start ← IO.monoNanosNow
  let ictx := Parser.mkInputContext params.code "<lath>"
  let (header, parser, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors || (headerToImports header).map (·.module) != #[`Init, `Mathlib.Data.Real.Basic] then
    return failure "rejected" "Expected import Mathlib.Data.Real.Basic"
  if let some result ← checkCommands base ictx parser then return result
  let state ← IO.processCommands ictx parser (Command.mkState base msgs opts)
  let elaborated ← IO.monoNanosNow
  let messages := state.commandState.messages
  let mut diagnostics := #[]
  let mut rejected := messages.hasErrors
  for m in messages.toList do
    let severity := match m.severity with
      | .error => "error"
      | .warning => "warning"
      | .information => "information"
    if m.data.kind == `hasSorry then rejected := true
    unless m.isSilent do
      diagnostics := diagnostics.push <|
        diagnostic severity (← m.data.toString) m.pos.line (m.pos.column + 1)
  if rejected then
    return Json.mkObj [("status", .str "rejected"), ("diagnostics", .arr diagnostics)]
  let env := state.commandState.env
  let locals := env.constants.foldStage2 (fun acc n _ => n :: acc) []
  let (aux, declared) := locals.partition (liftedProof env params.names)
  if (declared.map Name.toString).toArray.qsort (· < ·) != params.names.qsort (· < ·) then
    return failure "audit_failed" "The local declaration list differs from the request"
  let ((result, searchNs), _, _) ← (audit params).toIO
    {fileName := "<lath>", fileMap := ictx.fileMap, options := opts} {env}
  let endTime ← IO.monoNanosNow
  if let .arr errors := result.getObjValD "diagnostics" then
    diagnostics := diagnostics ++ errors
  let times := Json.mkObj [("elaboration", toJson (elaborated - start)),
     ("audit", toJson (endTime - elaborated - searchNs)), ("search", toJson searchNs)]
  let result := result.setObjVal! "auxiliaries" (toJson ((aux.map Name.toString).toArray.qsort (· < ·)))
  return (result.setObjVal! "timingsNs" times).setObjVal! "diagnostics" (.arr diagnostics)

private def errorResponse (id : Json) (code message : String) : Json :=
  Json.mkObj [("version", toJson 1), ("id", id),
    ("error", Json.mkObj [("code", toJson code), ("message", toJson message)])]

private def respond (env : Environment) (importsNs : Nat) (line : String) : IO Json := do
  let .ok req := Json.parse line | return errorResponse .null "parse_error" "Invalid JSON"
  let .ok number := req.getObjValAs? Int "id"
    | return errorResponse .null "invalid_request" "Expected integer id"
  let id := toJson number
  let ok result := Json.mkObj [("version", toJson 1), ("id", id), ("result", result)]
  if req.getObjValD "version" != toJson 1 then
    return errorResponse id "unsupported_version" "Expected protocol version 1"
  match req.getObjValD "method" with
  | .str "capabilities" =>
    return ok <| Json.mkObj [
      ("methods", toJson #["capabilities", "verify"]), ("leanVersion", toJson Lean.versionString),
      ("features", toJson #["collectAxioms", "typeExpr", "bodyExpr", "expand", "search"]),
      ("trustLevel", toJson 0), ("imports", toJson #["Mathlib.Data.Real.Basic"]),
      ("timingsNs", Json.mkObj [("imports", toJson importsNs)])]
  | .str "verify" =>
    let .ok params := req.getObjValAs? Params "params"
      | return errorResponse id "invalid_params" "Expected code, names and optional expand, search, budget"
    let requested := params.expand?.getD #[] ++ params.search?.getD #[]
    unless !params.names.isEmpty && requested.all params.names.contains do
      return errorResponse id "invalid_params" "Expected nonempty names covering all requested declarations"
    try
      return ok (← verify env params)
    catch e =>
      return errorResponse id "backend_error" e.toString
  | _ => return errorResponse id "method_not_found" "Unknown method"

end Lath.Worker

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let start ← IO.monoNanosNow
  enableInitializersExecution
  let base ← importModules #[{module := `Mathlib.Data.Real.Basic}]
    Lath.Worker.opts (trustLevel := 0) (loadExts := true)
  let elapsed := (← IO.monoNanosNow) - start
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let reply ← Lath.Worker.respond (base.setMainModule `LathInput) elapsed line
    stdout.putStrLn reply.compress
    stdout.flush
