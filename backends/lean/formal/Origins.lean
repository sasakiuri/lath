import Lean

/-!
An equation lemma can be realized independently in several import branches.
Keep each physical occurrence. Compare it to the first importing module and
to the declaration used by the combined environment before reporting a copy.
-/

open Lean

namespace Lath.Origins

private def sameTheorem (a b : TheoremVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.all == b.all &&
    a.type == b.type && a.value == b.value

-- Separate imports can each realize a recursive equation using a private
-- match splitter. Compare the actual declarations behind the two names.
-- Only the module component may change. Keep the strict default for
-- physical library exports, which require the original operand identities.
private def sameSplitter (env : Environment) (a b : Name) (source target : ModuleIdx) : Bool := Id.run do
  if env.getModuleIdxFor? a != some source || env.getModuleIdxFor? b != some target then
    return false
  let some (.defnInfo x) := env.find? a | return false
  let some (.defnInfo y) := env.find? b | return false
  return x.name == a && y.name == b && x.all == [a] && y.all == [b] &&
    x.safety == .safe && y.safety == .safe && x.hints == y.hints &&
    x.levelParams == y.levelParams && x.type == y.type && x.value == y.value

private def compareEquation (env : Environment) (first idx : ModuleIdx)
    (base copy : TheoremVal) : Option (Array Name) := do
  guard (base.name == copy.name && base.all == copy.all &&
    base.levelParams == copy.levelParams && base.type == copy.type)
  let .str _ "eq_def" := base.name | none
  let owner := env.header.modules[first.toNat]!.module
  let current := env.header.modules[idx.toNat]!.module
  let mut pairs : NameMap Name := {}
  let mut splitters := #[]
  for n in copy.value.getUsedConstants do
    let some user := privateToUserName? n | continue
    let .str _ "splitter" := user | continue
    if mkPrivateNameCore current user != n then continue
    let original := mkPrivateNameCore owner user
    guard (sameSplitter env original n first idx)
    pairs := pairs.insert n original
    splitters := splitters.push user
  guard (!splitters.isEmpty)
  let value := copy.value.replace fun e => do
    let .const n levels := e | none
    return .const (← pairs.find? n) levels
  guard (base.value == value)
  return splitters

/-- Return only copies compared with both the owner and the active theorem.
    The declaration exporter uses this roster when recovering physical modules. -/
def verifiedCopies (projects : Array Name) (allowSplitters := false) :
    MetaM (Array (Name × Name)) := do
  let mut verified := #[]
  let mut matched : NameSet := {}
  let env ← getEnv
  let out ← IO.FS.Handle.mk "LathOrigins.jsonl" .write
  for m in projects do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    unless data.constants.size == data.constNames.size do
      throwError "Inconsistent module inventory for {m}"
    let mut owned := #[]
    let mut copies := #[]
    let mut splitters := #[]
    for n in data.constNames, stored in data.constants do
      unless stored.name == n do throwError "Misidentified occurrence of {n}"
      let some first := env.getModuleIdxFor? n | throwError "Unowned declaration {n}"
      if first == idx then
        owned := owned.push n.toString
      else
        let owner := env.header.modules[first.toNat]!.module
        let original := env.header.moduleData[first.toNat]!.constants.find? (·.name == n)
        let some (.thmInfo base) := original | throwError "Unproven origin of {n} in {owner}"
        let .thmInfo copy := stored | throwError "Non-theorem copy of {n} in {m}"
        let some (.thmInfo active) := env.find? n | throwError "Missing theorem {n}"
        unless sameTheorem base copy do
          let some checked := if allowSplitters then compareEquation env first idx base copy else none
            | throwError "Inconsistent proof of {n} in {owner} and {m}"
          for user in checked do
            splitters := splitters.push (n.toString, user.toString)
        if sameTheorem base active || sameTheorem copy active then
          matched := matched.insert n
        verified := verified.push (m, n)
        copies := copies.push (n.toString, owner.toString)
    let fields := [("module", toJson m.toString),
      ("owned", toJson (owned.qsort (· < ·))),
      ("copies", toJson (copies.qsort (·.1 < ·.1)))]
    let extra := if allowSplitters then [("splitters", toJson splitters)] else []
    out.putStrLn (Json.mkObj (fields ++ extra)).compress
  for (_, n) in verified do
    unless matched.contains n do throwError "Unattested active proof of {n}"
  out.flush
  return verified

def inspect (projects : Array Name) (allowSplitters := false) : MetaM Unit := do
  discard <| verifiedCopies projects allowSplitters

end Lath.Origins
