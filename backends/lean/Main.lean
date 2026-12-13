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
  closure? : Option Nat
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

-- The graph is closed over de Bruijn indices. Open binders only while
-- asking Lean which argument a particular application has consumed.
-- The same bvar may have different types in two contexts.
private partial def node (e : Expr) (locals : Array Expr) : StateT Dag MetaM Nat := do
  unless e.hasLooseBVars do
    if let some i := (← get).ids[ExprStructEq.mk e]? then return i
  let obj (kind : String) fields := Json.mkObj (("kind", toJson kind) :: fields)
  let data ← match e with
    | .bvar i => pure <| obj "bvar" [("index", toJson i)]
    | .fvar _ | .mvar _ => throwError "Open expression in a kernel declaration"
    | .sort level => pure <| obj "sort" [("level", levelData level)]
    | .const n ls => pure <| obj "const" [("name", toJson n.toString), ("levels", toJson (ls.map levelData))]
    | .app f a => do
      let .forallE _ _ _ bi ← Meta.whnf (← Meta.inferType (f.instantiateRev locals))
        | throwError "Expected a function in a checked application"
      pure <| obj "app" [("function", toJson (← node f locals)),
        ("argument", toJson (← node a locals)), ("binderInfo", toJson (reprStr bi))]
    | .lam n t b bi | .forallE n t b bi => do
      let domain ← node t locals
      let body ← Meta.withLocalDecl n bi (t.instantiateRev locals) fun x => node b (locals.push x)
      pure <| obj (if e.isLambda then "lambda" else "forall")
        [("name", toJson n.toString), ("binderInfo", toJson (reprStr bi)),
         ("domain", toJson domain), ("body", toJson body)]
    | .letE n t v b nd => do
      let domain ← node t locals
      let value ← node v locals
      let body ← Meta.withLetDecl n (t.instantiateRev locals) (v.instantiateRev locals) fun x =>
        node b (locals.push x)
      pure <| obj "let" [("name", toJson n.toString), ("type", toJson domain),
        ("value", toJson value), ("body", toJson body), ("nonDependent", toJson nd)]
    | .lit (.natVal n) => pure <| obj "nat" [("value", toJson (toString n))]
    | .lit (.strVal s) => pure <| obj "string" [("value", toJson s)]
    | .mdata _ b => return ← node b locals
    | .proj n i b => pure <| obj "proj" [("name", toJson n.toString), ("index", toJson i),
                                         ("structure", toJson (← node b locals))]
  let i := (← get).nodes.size
  modify fun s => {ids := if e.hasLooseBVars then s.ids else s.ids.insert ⟨e⟩ i,
                   nodes := s.nodes.push data}
  return i

private def coreExpr (e : Expr) : MetaM (Json × Array Nat) := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars then
    throwError "Open expression in a kernel declaration"
  let (root, graph) ← (node e #[]).run {}
  let instances := graph.nodes.zipIdx.filterMap fun (item, i) =>
    if item.getObjValD "kind" == .str "app" &&
        item.getObjValD "binderInfo" == .str (reprStr BinderInfo.instImplicit) then
      some i
    else none
  return (Json.mkObj [("root", toJson root), ("nodes", .arr graph.nodes)], instances)

private def explicitText (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.explicit true |>.setBool `pp.notation false
      |>.setBool `pp.proofs true |>.setBool `pp.deepTerms true |>.setNat `pp.maxSteps 100000) do
    return (← Meta.ppExpr e).pretty

private def frameLimit := 32 * 1024 * 1024

-- Lean's foldConsts traverses the argument of a projection but does not
-- report the structure named by the projection itself.
private def exprDeps (e : Expr) : MetaM NameSet := do
  let names := e.getUsedConstantsAsSet
  if (e.find? Expr.isProj).isNone then return names
  let (_, names) ← (e.forEach fun
      | .proj name _ _ => modify fun s : NameSet => s.insert name
      | _ => pure () : StateT NameSet MetaM Unit).run names
  return names

private def directDeps (info : ConstantInfo) : MetaM (String × NameSet) := do
  let deps ← exprDeps info.type
  match info with
  | .axiomInfo _ => return ("axiom", deps)
  | .quotInfo _ => return ("quot", deps)
  | .defnInfo d => return ("def", deps ++ (← exprDeps d.value))
  | .thmInfo d => return ("theorem", deps ++ (← exprDeps d.value))
  | .opaqueInfo d => return ("opaque", deps ++ (← exprDeps d.value))
  | .ctorInfo d => return ("ctor", deps.insert d.induct)
  | .inductInfo d =>
    return ("inductive", (d.ctors ++ d.all.erase d.name).foldl NameSet.insert deps)
  | .recInfo d =>
    let mut names := d.all.foldl NameSet.insert deps
    for rule in d.rules do
      names := (names.insert rule.ctor) ++ (← exprDeps rule.rhs)
    return ("rec", names)

-- Use kernel identities throughout the traversal. Inductive types and
-- recursors can form cycles, and distinct Names must never merge on the wire.
private def dependencyClosure (env : Environment) (roots : Array (Name × Array Name)) :
    MetaM Json := do
  let mut pending := roots.map Prod.fst
  let mut seen : NameSet := {}
  let mut labels : Std.HashSet String := {}
  let mut parents : Std.HashMap Name (Array Name) := {}
  let mut axioms := #[]
  let mut rows : Array (String × Json) := #[]
  let mut bytes := 0
  repeat
    let some name := pending.back? | break
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let label := name.toString
    if name.isAnonymous || label.isEmpty || label.contains (Char.ofNat 0) || labels.contains label then
      throwError "Ambiguous dependency identity {name}"
    labels := labels.insert label
    let some info := env.checked.get.find? name | throwError "Missing dependency {name}"
    if info.isUnsafe || info.isPartial || info.name != name then
      throwError "Invalid kernel dependency {name}"
    let (kind, deps) ← directDeps info
    if kind == "axiom" then axioms := axioms.push name
    let mut names := #[]
    -- Each row needs at least 39 bytes for keys and JSON punctuation.
    -- The final wire check includes escaping, the envelope and the newline.
    bytes := bytes + label.utf8ByteSize + kind.utf8ByteSize + 39
    for dep in deps do
      let text := dep.toString
      bytes := bytes + text.utf8ByteSize + 2
      names := names.push text
      parents := parents.alter dep fun users => some ((users.getD #[]).push name)
      if !seen.contains dep then pending := pending.push dep
    if bytes > frameLimit then throwError "Dependency closure exceeds the frame limit"
    rows := rows.push (label, Json.mkObj [("name", .str label), ("kind", .str kind),
      ("dependencies", toJson (names.qsort (· < ·)))])
  -- Check each root, including lifted proofs, independently against Lean.
  -- Walking backwards from each axiom avoids retracing the same dependencies
  -- for every declaration in a manuscript.
  for (_, expected) in roots do
    unless expected.all axioms.contains do throwError "Missing axiom in dependency closure"
  for ax in axioms do
    let mut uses : NameSet := {}
    let mut queue := #[ax]
    repeat
      let some name := queue.back? | break
      queue := queue.pop
      if uses.contains name then continue
      uses := uses.insert name
      queue := queue ++ parents.getD name #[]
    for (root, expected) in roots do
      if uses.contains root != expected.contains ax then
        throwError "Axiom inventory mismatch for {root} at {ax}"
  return .arr ((rows.qsort fun a b => a.1 < b.1).map Prod.snd)

private def audit (params : Params) (aux : Array String) : MetaM (Json × Nat) := do
  let env ← getEnv
  let mut declarations := #[]
  let mut auxiliaryEvidence := #[]
  let mut expansions := Json.mkObj []
  let mut axioms := Json.mkObj []
  let mut unapproved := Json.mkObj []
  let mut status := "accepted"
  let mut roots := #[]
  for name in params.names ++ aux do
    let n := name.toName
    let some info := env.checked.get.find? n
      | return (failure "audit_failed" s!"Missing declaration {name}", 0)
    if (env.getModuleIdxFor? n).isSome || info.isUnsafe || info.isPartial then
      return (failure "audit_failed" s!"Expected a local, safe declaration {name}", 0)
    let some body := info.value?
      | return (failure "audit_failed" s!"No body for {name}", 0)
    let usedNames ← collectAxioms n
    if params.closure?.isSome then roots := roots.push (n, usedNames)
    let used := (usedNames.map (·.toString)).qsort (· < ·)
    let extra := used.filter fun a => !#["propext", "Classical.choice", "Quot.sound"].contains a
    if !extra.isEmpty || body.hasSorry || info.type.hasSorry then status := "audit_failed"
    unless aux.contains name do
      axioms := axioms.setObjVal! name (toJson used)
      unapproved := unapproved.setObjVal! name (toJson extra)
    let deps := ((info.type.getUsedConstants ++ body.getUsedConstants).toList.eraseDups
                 |>.map (·.toString) |>.toArray).qsort (· < ·)
    let kind := if info.isTheorem then "theorem" else "def"
    let (typeExpr, typeInstances) ← coreExpr info.type
    let (bodyExpr, bodyInstances) ← coreExpr body
    let instances := Json.mkObj [("typeExpr", toJson typeInstances), ("bodyExpr", toJson bodyInstances)]
    let decl := Json.mkObj [
      ("name", toJson name), ("kind", toJson kind),
      ("type", toJson (← Meta.ppExpr info.type).pretty), ("typeExpr", typeExpr),
      ("bodyExpr", bodyExpr), ("instances", instances), ("axioms", toJson used),
      ("imports", toJson (env.header.imports.map (·.module.toString))),
      ("dependencies", toJson deps), ("levelParams", toJson (info.levelParams.map (·.toString)))]
    if (params.expand?.getD #[]).contains name then
      let expansion := s!"{kind} {name} : {← explicitText info.type} :=\n{← explicitText body}"
      if expansion.contains '⋯' then
        return (failure "audit_failed" s!"Truncated expansion for {name}", 0)
      expansions := expansions.setObjVal! name (toJson expansion)
    if aux.contains name then
      auxiliaryEvidence := auxiliaryEvidence.push (decl.setObjVal! "owner" (toJson n.getPrefix.toString))
    else
      declarations := declarations.push decl
  let closure ← if params.closure?.isSome then do
      try pure (some (← dependencyClosure env roots))
      catch e =>
        if e.isInterrupt || e.isRuntime then throw e
        return (failure "audit_failed" (← e.toMessageData.toString), 0)
    else pure none
  let start ← IO.monoNanosNow
  let mut search := Json.mkObj []
  -- Each declaration has one budget, even when a client repeats its name.
  for name in (params.search?.getD #[]).toList.eraseDups do
    let candidate ← searchDeclaration name.toName (params.budget?.getD 32)
    search := search.setObjVal! name candidate
  let result := Json.mkObj [
    ("status", toJson status), ("axioms", axioms), ("unapproved", unapproved),
    ("declarations", .arr declarations), ("auxiliaryEvidence", .arr auxiliaryEvidence),
    ("expansions", expansions), ("search", search)]
  let result := closure.elim result (result.setObjVal! "closure")
  return (result, (← IO.monoNanosNow) - start)

-- The trusted front end emits only declarations and independent examples.
-- Reject directives or early end-of-input commands before running elaborators.
-- Keep Lean's ordinary frontend for kernel checking and message collection.
private def checkCommands (base : Environment) (ctx : Parser.InputContext)
    (first : Parser.ModuleParserState) (requested : Array String) : IO (Option Json) := do
  let mut pos := first
  let mut declared := #[]
  repeat
    let (cmd, next, messages) := Parser.parseCommand ctx {env := base, options := opts} pos {}
    for m in messages.toList do
      if m.severity == .error then
        return some (failure "rejected" (← m.data.toString) m.pos.line (m.pos.column + 1))
    if cmd.isOfKind ``Parser.Command.eoi then
      if declared != requested then
        return some (failure "audit_failed" "The ordered declarations differ from the request")
      return none
    let decl := cmd.isOfKind ``Parser.Command.declaration &&
      #[``Parser.Command.theorem, ``Parser.Command.definition, ``Parser.Command.example].contains cmd[1].getKind
    unless decl || cmd.isOfKind `lemma do
      let p := ctx.fileMap.toPosition (cmd.getPos?.getD pos.pos)
      return some (failure "rejected" "Expected a theorem, definition or example" p.line (p.column + 1))
    -- Environment enumeration is unordered. Check names at their source
    -- declarations as well, before generated nested theorems exist.
    unless cmd[1].isOfKind ``Parser.Command.example do
      let ident := cmd[1][1][0]
      if !ident.isIdent then return some (failure "rejected" "Expected a named declaration")
      declared := declared.push ident.getId.toString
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
  if let some result ← checkCommands base ictx parser params.names then return result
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
  let auxiliaryNames := (aux.map Name.toString).toArray.qsort (· < ·)
  let ((result, searchNs), _, _) ← (audit params auxiliaryNames).toIO
    {fileName := "<lath>", fileMap := ictx.fileMap, options := opts} {env}
  let endTime ← IO.monoNanosNow
  if let .arr errors := result.getObjValD "diagnostics" then
    diagnostics := diagnostics ++ errors
  let times := Json.mkObj [("elaboration", toJson (elaborated - start)),
     ("audit", toJson (endTime - elaborated - searchNs)), ("search", toJson searchNs)]
  let result := result.setObjVal! "auxiliaries" (toJson auxiliaryNames)
  return (result.setObjVal! "timingsNs" times).setObjVal! "diagnostics" (.arr diagnostics)

-- Lean's general JSON parser overwrites duplicate object keys. Keep its
-- string decoder, but enforce the shallow request grammar before constructing
-- a map. Requests contain only objects, strings, string arrays and naturals.
namespace Wire
open Std.Internal.Parsec Std.Internal.Parsec.String
private abbrev P := Std.Internal.Parsec.String.Parser

private def quoted : P String := do
  skipChar '"'
  let value ← Json.Parser.str
  -- Lean 4.19 decodes UTF-16 surrogate escapes as NUL. Require direct
  -- UTF-8 for supplementary characters rather than altering the source.
  if value.contains '\x00' then fail "NUL or unsupported Unicode escape"
  return value

private def scalar : P Json := do
  if (← peek!) == '"' then return .str (← quoted)
  let first ← digit
  if first == '0' then return toJson 0
  let mut n := first.toNat - '0'.toNat
  for _ in [:63] do
    if !(← peek!).isDigit then break
    n := n * 10 + (← digit).toNat - '0'.toNat
  return toJson n

private def field : P Json := do
  if (← peek!) != '[' then return ← scalar
  skip; ws
  let mut items := #[]
  if (← peek!) != ']' then
    repeat
      items := items.push (.str (← quoted))
      ws
      if (← peek!) != ',' then break
      skip; ws
  skipChar ']'
  return .arr items

private def object (value : P Json) : P Json := do
  skipChar '{'; ws
  let mut result := Json.mkObj []
  if (← peek!) != '}' then
    repeat
      let key ← quoted
      if (result.getObjVal? key).isOk then fail "Duplicate JSON field"
      ws; skipChar ':'; ws
      result := result.setObjVal! key (← value)
      ws
      if (← peek!) != ',' then break
      skip; ws
  skipChar '}'
  return result

private def frame : P Json := do
  ws
  let request ← object (do if (← peek!) == '{' then object field else scalar)
  ws; eof
  return request

def parse (line : String) : Except String Json := frame.run line

def only (data : Json) (keys : Array String) : Bool :=
  match data with
  | .obj fields => fields.fold (fun valid key _ => valid && keys.contains key) true
  | _ => false

end Wire

private def errorResponse (id : Json) (code message : String) : Json :=
  Json.mkObj [("version", toJson 2), ("id", id),
    ("error", Json.mkObj [("code", toJson code), ("message", toJson message)])]

private def respond (env : Environment) (importsNs : Nat) (last : IO.Ref Nat)
    (line : String) : IO Json := do
  if !line.endsWith "\n" || line.utf8ByteSize > frameLimit then
    return errorResponse .null "invalid_frame" "Expected a bounded LF-terminated request"
  let .ok req := Wire.parse line | return errorResponse .null "parse_error" "Invalid protocol JSON"
  let .ok number := req.getObjValAs? Nat "id"
    | return errorResponse .null "invalid_request" "Expected positive integer id"
  let id := toJson number
  if number <= (← last.get) then
    return errorResponse id "stale_request" "Expected increasing positive id"
  last.set number
  let ok result := Json.mkObj [("version", toJson 2), ("id", id), ("result", result)]
  if req.getObjValD "version" != toJson 2 then
    return errorResponse id "unsupported_version" "Expected protocol version 2"
  unless Wire.only req #["version", "id", "method", "params"] do
    return errorResponse id "invalid_request" "Unexpected envelope field"
  let data := req.getObjValD "params"
  match req.getObjValD "method" with
  | .str "capabilities" =>
    unless Wire.only data #[] do
      return errorResponse id "invalid_params" "Expected an empty object"
    return ok <| Json.mkObj [
      ("methods", toJson #["capabilities", "verify"]), ("leanVersion", toJson Lean.versionString),
      ("features", toJson #["collectAxioms", "typeExpr", "bodyExpr", "instances", "expand", "search"]),
      ("trustLevel", toJson 0), ("imports", toJson (env.header.imports.map (·.module.toString))),
      ("timingsNs", Json.mkObj [("imports", toJson importsNs)])]
  | .str "verify" =>
    unless Wire.only data #["code", "names", "expand", "search", "budget", "closure"] do
      return errorResponse id "invalid_params" "Unexpected verification field"
    if let .ok version := data.getObjVal? "closure" then
      if version != toJson 1 then
        return errorResponse id "invalid_params" "Expected dependency closure version 1"
    let .ok params := req.getObjValAs? Params "params"
      | return errorResponse id "invalid_params" "Expected code, names and optional expand, search, budget"
    let names := Std.HashSet.ofArray params.names
    let expand := params.expand?.getD #[]
    let requested := expand ++ params.search?.getD #[]
    unless !names.isEmpty && names.size == params.names.size && !names.contains "" &&
        (Std.HashSet.ofArray expand).size == expand.size && requested.all names.contains &&
        (params.budget?.getD 32) <= 4096 do
      return errorResponse id "invalid_params" "Invalid declaration inventory or budget"
    try
      return ok (← verify env params)
    catch e =>
      return errorResponse id "backend_error" e.toString
  | _ => return errorResponse id "method_not_found" "Unknown method"

private def encodeResponse (reply : Json) : String :=
  let line := reply.compress
  if line.utf8ByteSize >= frameLimit then
    (errorResponse (reply.getObjValD "id") "backend_error" "Response exceeds frame limit").compress
  else line

end Lath.Worker

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let start ← IO.monoNanosNow
  enableInitializersExecution
  let base ← importModules #[{module := `Mathlib.Data.Real.Basic}]
    Lath.Worker.opts (trustLevel := 0) (loadExts := true)
  let elapsed := (← IO.monoNanosNow) - start
  let last ← IO.mkRef 0
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let reply ← Lath.Worker.respond (base.setMainModule `LathInput) elapsed last line
    stdout.putStrLn (Lath.Worker.encodeResponse reply)
    stdout.flush
