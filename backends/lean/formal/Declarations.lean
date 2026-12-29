import Lean

/-!
Observe the *checked* declarations in a list of imported modules.
Read both proofs and types from the kernel environment. These records
are for inspection and import, not an input language for the checker.
No declaration here is added to a library under test.
-/
open Lean
namespace Lath.Declarations

-- Name.toString alone does not distinguish numeric components, escaped
-- strings and the anonymous name. Record components from the root.
private def path (n : Name) : Json :=
  .arr <| n.components.toArray.map fun
    | .anonymous => .null
    | .str _ s => .str s
    | .num _ i => toJson i

private def level : Level → Json
  | .zero => toJson 0
  | .succ n => .arr #[.str "succ", level n]
  | .max l r => .arr #[.str "max", level l, level r]
  | .imax l r => .arr #[.str "imax", level l, level r]
  | .param n => .arr #[.str "param", path n]
  | .mvar _ => .null

private structure Terms where
  seen : Std.HashMap ExprStructEq Nat := {}
  size : Nat := 0

-- Sharing over loose indices is valid for syntax only. In particular
-- the indices cannot be treated as globally typed free variables.
private partial def term (out : IO.FS.Handle) (e : Expr) : StateT Terms MetaM Nat := do
  if let some idx := (← get).seen[ExprStructEq.mk e]? then return idx
  let fields ← match e with
    | .bvar i => pure #[.str "bound", toJson i]
    | .fvar _ | .mvar _ => throwError "Open kernel expression"
    | .sort u => pure #[.str "sort", level u]
    | .const n us => pure #[.str "constant", path n, .arr (us.toArray.map level)]
    | .app f x => pure #[.str "apply", toJson (← term out f), toJson (← term out x)]
    | .lam n t b bi | .forallE n t b bi =>
      pure #[.str (if e.isLambda then "function" else "forall"), path n.eraseMacroScopes, toJson (reprStr bi),
        toJson (← term out t), toJson (← term out b)]
    | .letE n t v b nd =>
      pure #[.str "let", path n.eraseMacroScopes, toJson nd, toJson (← term out t), toJson (← term out v),
        toJson (← term out b)]
    | .lit (.natVal n) => pure #[.str "natural", .str (toString n)]
    | .lit (.strVal s) => pure #[.str "string", .str s]
    | .mdata _ b => return ← term out b
    | .proj n i x => pure #[.str "project", path n, toJson i, toJson (← term out x)]
  let idx := (← get).size
  out.putStrLn (Json.arr fields).compress
  modify fun s => {size := idx+1, seen := s.seen.insert ⟨e⟩ idx}
  return idx

private def hints : ReducibilityHints → Json
  | .opaque => .str "opaque"
  | .regular height => toJson height.toNat
  | .abbrev => .str "abbrev"

private def declaration (out : IO.FS.Handle) (simpSet : Meta.SimpTheorems)
    (info : ConstantInfo) : StateT Terms MetaM Unit := do
  let type ← term out info.type
  let data ← match info with
    | .defnInfo d => pure #[.str "definition", toJson (← term out d.value), hints d.hints]
    | .thmInfo d => pure #[.str "theorem", toJson (← term out d.value)]
    | .inductInfo d =>
      if d.all != [d.name] || d.numNested != 0 || d.isRec then
        throwError "Unsupported inductive {d.name}"
      pure #[.str "inductive", toJson d.numParams, .arr (d.ctors.toArray.map path)]
    | .ctorInfo d => pure #[.str "constructor", path d.induct, toJson d.cidx]
    | .recInfo d => do
      let rules ← d.rules.toArray.mapM fun r => do
        pure <| Json.arr #[path r.ctor, toJson r.nfields, toJson (← term out r.rhs)]
      pure #[.str "recursor", .arr (d.all.toArray.map path), .arr rules, toJson d.k]
    | _ => throwError "Unsupported declaration {info.name}"
  let n := info.name
  let reducibility := match ← getReducibilityStatus n with
    | .semireducible => "semireducible"
    | .reducible => "reducible"
    | .irreducible => "irreducible"
    | .implicitReducible => "implicit"
    | .instanceReducible => "instance"
  let priority ← Meta.getInstancePriority? n
  let desc := Json.mkObj [
    ("name", path n), ("display", toJson n.toString), ("unsafe", toJson info.isUnsafe),
    ("partial", toJson info.isPartial),
    ("parameters", .arr (info.levelParams.toArray.map path)),
    ("type", toJson type), ("content", .arr data),
    ("reducibility", toJson reducibility), ("instance", toJson priority),
    ("protected", toJson (isProtected (← getEnv) n)),
    ("simp", toJson (simpSet.isLemma (.decl n))),
    ("statement", toJson ((← Meta.ppExpr info.type).pretty 100))]
  out.putStrLn desc.compress

/-- The default accepts only a module's own declarations. When recovering
    physically repeated theorems, consume exactly the module/name pairs
    attested by Lath.Origins.verifiedCopies in this environment. -/
def inspect (projects : Array Name) (verified : Array (Name × Name) := #[]) : MetaM Unit := do
  let mut accepted := 0
  let env ← getEnv
  let simpSet ← Meta.getSimpTheorems
  let out ← IO.FS.Handle.mk "LathDeclarations.jsonl" .write
  for m in projects do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    let names := data.constNames.qsort Name.lt
    out.putStrLn (Json.mkObj [("module", toJson m.toString),
      ("imports", toJson (data.imports.map fun i => i.module.toString)),
      ("count", toJson names.size)]).compress
    let mut terms : Terms := {}
    for n in names do
      let some info := env.find? n | throwError "Missing declaration {n}"
      let some first := env.getModuleIdxFor? n | throwError "Unowned declaration {n}"
      unless info.name == n do throwError "Misidentified declaration {n}"
      if first != idx then
        unless verified.contains (m, n) do throwError "Unexpected origin of {n}"
        let .thmInfo _ := info | throwError "Non-theorem copy of {n}"
        accepted := accepted + 1
      let (_, next) ← (declaration out simpSet info).run terms
      terms := next
    out.flush
  unless accepted == verified.size do throwError "Unused declaration copy attestations"

end Lath.Declarations
