import Mathlib.Data.Real.Basic
import Lean

/-!
Extract specialized signatures directly from the pinned environment. The
theorem index is never parsed as Lean input. Only the names and domains in
this file may be probed. Every specialization must pass the kernel.
-/

open Lean Meta
namespace IndexSignatures

private def shared : Array Name := #[
  `Eq.refl, `Eq.symm, `Eq.trans, `add_comm, `add_assoc, `add_zero, `zero_add,
  `mul_comm, `mul_assoc, `one_mul, `mul_one, `le_refl, `le_trans, `lt_trans,
  `le_of_lt, `le_antisymm, `add_le_add, `mul_nonneg, `Set.Subset.refl, `Set.Subset.trans
]

private def domain (ty : Expr) : MetaM String := do
  if ty.isProp then return "Prop"
  if ty.isConstOf ``Nat then return "ℕ"
  if ty.isConstOf ``Real then return "ℝ"
  if ty.isAppOfArity ``Set 1 then
    if ty.appArg!.isConstOf ``Nat then return "Set ℕ"
    if ty.appArg!.isConstOf ``Real then return "Set ℝ"
  throwError "Unindexed domain {ty}"

private def checkInstance (arg : Expr) : MetaM Unit := do
  let expected ← synthInstance (← inferType arg)
  unless ← isDefEq arg expected do
    throwError "Noncanonical instance {arg}, expected {expected}"

private def operators : List (Name × String) := [
  (``Eq, "="), (``LE.le, "≤"), (``LT.lt, "<"), (``HasSubset.Subset, "⊆"),
  (``HAdd.hAdd, "+"), (``HMul.hMul, "*"), (``And, "∧"), (``Or, "∨"), (``Iff, "↔")
]

private partial def tree (e : Expr) : MetaM Json := do
  let ty ← domain (← inferType e)
  if let .fvar id := e then
    return toJson #["var", ty, (← id.getDecl).userName.toString]
  if let .forallE _ p q _ := e then
    unless ← isProp p <&&> isProp q do throwError "Unexpected quantifier {e}"
    return .arr #[.str "→", .str ty, ← tree p, ← tree q]
  let args := e.getAppArgs
  if e.isAppOfArity ``OfNat.ofNat 3 then
    checkInstance args[2]!
    let .lit (.natVal n) := args[1]! | throwError "Unexpected numeral {e}"
    return toJson #["number", ty, toString n]
  if e.isAppOfArity ``HPow.hPow 6 then
    checkInstance args[3]!
    unless (← tree args[5]!) == toJson #["number", "ℕ", "2"] do
      throwError "Only a natural square is indexed"
    return .arr #[.str "^ 2", .str ty, ← tree args[4]!]
  let some op := operators.lookup e.getAppFn.constName!
    | throwError "Unknown operation {e}"
  if args.size > 3 then checkInstance args[args.size - 3]!
  return .arr #[.str op, .str ty, ← tree args[args.size - 2]!, ← tree args.back!]

-- Traverse the actual telescope in order. Typeclass parameters may occur
-- between scalar parameters. No unused parameter or hypothesis is dropped.
private partial def specialize (name : Name) (scalar term : Expr)
    (locals : Array Expr := #[]) (premises : Array Json := #[]) : MetaM Json := do
  let term ← instantiateMVars term
  let ty ← instantiateMVars (← inferType term)
  if let .forallE _ d _ bi := ty then
    if bi.isInstImplicit then
      let instanceArg ← synthInstance d
      return ← specialize name scalar (mkApp term instanceArg) locals premises
    if d.isSort && !d.isProp then
      unless ← isDefEq d (← inferType scalar) do throwError "Unexpected universe {d}"
      return ← specialize name scalar (mkApp term scalar) locals premises
    if ← isProp d then
      let premise ← tree d
      return ← withLocalDeclD `h d fun h =>
        specialize name scalar (mkApp term h) (locals.push h) (premises.push premise)
    let labels := if d.isProp then #[`P, `Q] else if d.isAppOf ``Set then #[`A, `B, `C]
                  else #[`a, `b, `c, `d]
    let some label := labels[locals.size]? | throwError "Unexpected parameter {d}"
    return ← withLocalDeclD label d fun x =>
      specialize name scalar (mkApp term x) (locals.push x) premises
  let value ← mkLambdaFVars locals term
  let statement ← mkForallFVars locals ty
  if value.hasMVar || value.hasSorry || value.hasFVar || statement.hasMVar ||
      statement.hasSorry || statement.hasFVar || term.getAppFn.constName? != some name then
    throwError "Unresolved specialization of {name}"
  for x in locals do
    if ← isProp (← inferType x) then continue
    let appears ← locals.anyM fun y => return (← inferType y).containsFVar x.fvarId!
    unless appears || ty.containsFVar x.fvarId! do
      throwError "The index cannot represent an unused parameter of {name}"
  let probe ← mkFreshId
  addDecl <| .thmDecl { name := probe, levelParams := [], type := statement, value := value }
  for ax in ← collectAxioms probe do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax} in {name}"
  return Json.mkObj [("name", toJson name.toString), ("conclusion", ← tree ty),
                     ("prerequisites", .arr premises)]

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
run_meta do
  let mut rows := #[]
  for scalar in #[``Nat, ``Real] do
    for name in shared do
      rows := rows.push (← specialize name (mkConst scalar) (← mkConstWithFreshMVarLevels name))
  for name in #[`Nat.zero_le, `sq_nonneg, `And.intro, `Or.inl, `Or.inr, `Iff.intro] do
    let scalar := if name == `Nat.zero_le then mkConst ``Nat
                  else if name == `sq_nonneg then mkConst ``Real else mkSort .zero
    rows := rows.push (← specialize name scalar (← mkConstWithFreshMVarLevels name))
  IO.println (Json.arr rows).compress

end IndexSignatures
