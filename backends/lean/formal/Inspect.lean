import Lean

/-!
Inspection for the pinned public development projects.
The driver prepends an approved import and appends a closed list of targets.
Keep this separate from the local worker and its import policy.

The DAG and dependency walkers below adapt the 4.19 worker's evidence format
to imported module declarations. They retain all implicit applications and
record direct edges before the host checks each transitive axiom inventory.
-/

open Lean
namespace Lath.Reference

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
  describe : Bool := false
  binders : Array Json := #[]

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
  if (← get).describe then
    match e with
    | .lam _ t _ _ | .letE _ t _ _ _ =>
      let descr := (← Meta.ppExpr (t.instantiateRev locals)).pretty 120
      let item := Json.mkObj [("node", toJson i), ("type", toJson descr)]
      modify fun s => {s with binders := s.binders.push item}
    | _ => pure ()
  modify fun s => {s with
    ids := if e.hasLooseBVars then s.ids else s.ids.insert ⟨e⟩ i
    nodes := s.nodes.push data}
  return i

private def coreExpr (e : Expr) (describe := false) : MetaM (Json × Array Nat × Array Json) := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars then
    throwError "Open expression in a kernel declaration"
  let (root, graph) ← (node e #[]).run {describe}
  let instances := graph.nodes.zipIdx.filterMap fun (item, i) =>
    if item.getObjValD "kind" == .str "app" &&
        item.getObjValD "binderInfo" == .str (reprStr BinderInfo.instImplicit) then
      some i
    else none
  return (Json.mkObj [("root", toJson root), ("nodes", .arr graph.nodes)], instances, graph.binders)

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

private def moduleOf (env : Environment) (modules : Array Name) (name : Name) : MetaM Name := do
  let some idx := env.getModuleIdxFor? name | throwError "Unowned dependency {name}"
  return modules[idx.toNat]!

private def names (xs : NameSet) : Array String :=
  (xs.toArray.map toString).qsort (· < ·)

private def emit (out : IO.FS.Handle) (tag : String) (record : Json) : MetaM Unit :=
  out.putStrLn s!"Lath.{tag} {record.compress}"

private def signature (out : IO.FS.Handle) (env : Environment) (modules : Array Name)
    (name : Name) : MetaM Unit := do
  let some (.thmInfo thm) := env.find? name | throwError "Missing theorem {name}"
  let (ty, instances, _) ← coreExpr thm.type
  let statement := (← Meta.ppExpr thm.type).pretty 120
  let axioms ← collectAxioms name
  emit out "target" <| Json.mkObj [
    ("name", toJson name.toString), ("module", toJson (← moduleOf env modules name).toString),
    ("statement", toJson statement), ("typeExpr", ty), ("instances", toJson instances),
    ("levelParams", toJson (thm.levelParams.map toString)),
    ("typeDependencies", toJson (names (← exprDeps thm.type))),
    ("proofDependencies", toJson (names (← exprDeps thm.value))),
    ("axioms", toJson ((axioms.map toString).qsort (· < ·)))]

-- Emit one record per node so a large graph needs no single huge JSON string.
-- No traversal into the unrelated declarations of Mathlib or other modules.
def inspect (targets projects forbidden : Array Name) (challenge : Bool) : MetaM Unit := do
  let env ← getEnv
  for m in forbidden do
    if (env.getModuleIdx? m).isSome then throwError "Forbidden import {m}"
  let out ← IO.FS.Handle.mk (if challenge then "LathChallenge.jsonl" else "LathAudit.jsonl") .write
  for m in projects do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    emit out "module" <| Json.mkObj [
      ("name", toJson m.toString),
      ("imports", toJson (data.imports.map fun i => i.module.toString)),
      ("declarations", toJson ((data.constNames.map toString).qsort (· < ·)))]
  -- On later Lean pins this accessor projects the entire module table.
  let modules := env.header.moduleNames
  for target in targets do signature out env modules target
  out.flush
  if challenge then return
  let mut pending := targets
  let mut visited : NameSet := {}
  repeat
    let some name := pending.back? | break
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some info := env.find? name | throwError "Missing dependency {name}"
    if info.isUnsafe || info.isPartial || info.name != name then
      throwError "Unsafe or partial dependency {name}"
    let (kind, deps) ← directDeps info
    let owner ← moduleOf env modules name
    emit out "dependency" <| Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson kind),
      ("module", toJson owner.toString), ("dependencies", toJson (names deps))]
    for d in deps do
      if !visited.contains d then pending := pending.push d
  out.flush

private def inspectedTerm (name : Name) (params : List Name) (type body : Expr) : MetaM Json := do
  let (ty, typeInstances, _) ← coreExpr type
  let (value, instances, binders) ← coreExpr body true
  let axioms ← collectAxioms name
  return Json.mkObj [
    ("name", toJson name.toString),
    ("levelParams", toJson (params.map toString)),
    ("typeExpr", ty), ("typeInstances", toJson typeInstances),
    ("bodyExpr", value), ("bodyInstances", toJson instances), ("binders", .arr binders),
    ("typeDependencies", toJson (names (← exprDeps type))),
    ("proofDependencies", toJson (names (← exprDeps body))),
    ("axioms", toJson ((axioms.map toString).qsort (· < ·))),
    ("statement", toJson (← Meta.ppExpr type).pretty),
    ("proof", toJson (← Meta.ppExpr body).pretty)]

-- Inspect every user declaration of a freshly compiled module. Definition
-- bodies and proofs use the same scoped Core graph, with distinct tags.
def inspectValues (module : Name) (targets : Array Name)
    (compiled : Array Name := #[]) : MetaM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? module | throwError "Missing module {module}"
  let data := env.header.moduleData[idx.toNat]!
  unless data.constNames.qsort Name.lt == (targets ++ compiled).qsort Name.lt do
    throwError "Changed declarations in {module}: {data.constNames}"
  -- Lean 4.19 persists code generator artifacts in ordinary modules.
  -- Require the exact external roster and keep them out of logical terms.
  for n in compiled do
    let some (.defnInfo c) := env.find? n | throwError "Missing compiled definition {n}"
    unless env.getModuleIdxFor? n == some idx && c.safety == .unsafe do
      throwError "Unexpected compiler declaration {n}"
  let out ← IO.FS.Handle.mk "LathValues.jsonl" .write
  for n in targets do
    let some c := env.find? n | throwError "Missing declaration {n}"
    unless env.getModuleIdxFor? n == some idx && !c.isUnsafe && !c.isPartial do
      throwError "Expected a local safe declaration {n}"
    let (tag, body) ← match c with
      | .defnInfo d => pure ("definition", d.value)
      | .thmInfo t => pure ("theorem", t.value)
      | _ => throwError "Unexpected declaration kind {n}"
    if body.hasSorry || c.type.hasSorry then throwError "Incomplete declaration {n}"
    let used := (← exprDeps c.type) ++ (← exprDeps body)
    if compiled.any (used.contains ·) then throwError "Compiler dependency in {n}"
    emit out tag (← inspectedTerm n c.levelParams c.type body)
  out.flush

-- A separate pass on selected proofs. A draft under test may be local to
-- this input. Imported declarations still go through the module audit above.
def inspectProofs (targets forbidden : Array Name) : MetaM Unit := do
  let env ← getEnv
  for m in forbidden do
    if (env.getModuleIdx? m).isSome then throwError "Forbidden import {m}"
  let out ← IO.FS.Handle.mk "LathProofs.jsonl" .write
  for name in targets do
    let some (.thmInfo thm) := env.find? name | throwError "Missing theorem {name}"
    emit out "proof" (← inspectedTerm name thm.levelParams thm.type thm.value)
  out.flush

end Lath.Reference
