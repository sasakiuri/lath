import Lean

/-!
One-step search in a request's elaborated environment. The catalog restricts
which constants we try, not how we compare their mathematical types. No result
from this module certifies the user's declaration or adds a new one.
-/

open Lean Meta

namespace Lath

-- Keep the iteration order independent of Environment's hash tables.
private def catalog : Array Name := #[
  `NoMaxOrder.exists_gt, `NoMinOrder.exists_lt,
  `add_assoc, `add_comm, `add_le_add, `add_lt_add, `add_lt_add_of_le_of_lt,
  `add_lt_add_of_lt_of_le, `add_mul, `add_zero,
  `le_of_lt, `le_refl,
  `le_trans, `lt_add_of_pos_left, `lt_add_of_pos_right, `lt_add_one,
  `lt_of_le_of_lt, `lt_of_lt_of_le, `lt_trans, `mul_add, `mul_assoc, `mul_comm,
  `mul_one, `mul_self_nonneg, `mul_two, `one_mul, `pow_two, `sq_nonneg,
  `two_mul, `zero_add, `zero_le_one, `zero_lt_one
]

private def display (e : Expr) : MetaM String := do
  return (← ppExpr (← instantiateMVars e)).pretty

/-- Try a library theorem in isolation. Applying it unifies its conclusion
with the target and synthesizes typeclass arguments. Solve propositional
premises from the introduced binders, never guess a term for a witness. -/
private def tryLemma (target : Expr) (info : ConstantInfo) : MetaM (Option (Bool × Json)) :=
    withoutModifyingState do
  let goal ← mkFreshExprSyntheticOpaqueMVar target
  let subgoals ← try
    goal.mvarId!.applyConst info.name
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return none
  for subgoal in subgoals do
    unless ← subgoal.isAssigned do
      if ← isProp (← subgoal.getType) then
        discard <| subgoal.assumptionCore
  let mut remaining := #[]
  for subgoal in subgoals do
    unless ← subgoal.isAssigned do
      remaining := remaining.push (← display (← subgoal.getType))
  let mut term : Option String := none
  if remaining.isEmpty then
    let proof ← instantiateMVars goal
    if proof.hasMVar || proof.hasSorry then return none
    check proof
    unless ← isDefEq (← inferType proof) target do return none
    term := some (← display proof)
  return some (term.isSome, Json.mkObj [
    ("lemma", toJson info.name.toString), ("type", toJson (← display info.type)),
    ("term", toJson term), ("remaining", toJson remaining),
    ("metaChecked", toJson term.isSome), ("verified", toJson false)])

/-- Search the type of a theorem, without reading or reusing its proof.
Budget counts catalog entries inspected per declaration. -/
def searchDeclaration (decl : Name) (budget : Nat := 32) : MetaM Json := do
  let env ← getEnv
  let report (status : String) (work := 0) (target : Option String := none)
      (context : Array Json := #[]) (candidates : Array Json := #[]) := Json.mkObj [
    ("declaration", toJson decl.toString), ("target", toJson target),
    ("context", toJson context), ("budget", toJson budget), ("work", toJson work),
    ("status", toJson status), ("candidates", toJson candidates)]
  let some theoremInfo := env.find? decl | return report "unknown_declaration"
  unless theoremInfo.isTheorem do return report "not_theorem"
  forallTelescope theoremInfo.type fun locals target => do
    let context ← locals.mapM fun x => do
      let binder ← x.fvarId!.getDecl
      return Json.mkObj [("name", toJson (← display x)),
                         ("type", toJson (← display binder.type))]
    let mut work := 0
    let mut complete := #[]
    let mut pending := #[]
    for name in catalog do
      if work >= budget then break
      work := work + 1
      if name == decl then continue
      let some info := env.find? name | continue
      unless info.isTheorem do continue
      let some (solved, candidate) ← tryLemma target info | continue
      if solved then
        complete := complete.push candidate
      else
        pending := pending.push candidate
    let status := if !complete.isEmpty then "found"
                  else if work < catalog.size then "budget_exhausted"
                  else if !pending.isEmpty then "partial"
                  else "unresolved"
    return report status work (some (← display target)) context (complete ++ pending)

end Lath
