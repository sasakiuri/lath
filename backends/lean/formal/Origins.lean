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

/-- Return only copies compared with both the owner and the active theorem.
    The declaration exporter uses this roster when recovering physical modules. -/
def verifiedCopies (projects : Array Name) : MetaM (Array (Name × Name)) := do
  let mut verified := #[]
  let env ← getEnv
  let out ← IO.FS.Handle.mk "LathOrigins.jsonl" .write
  for m in projects do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    unless data.constants.size == data.constNames.size do
      throwError "Inconsistent module inventory for {m}"
    let mut owned := #[]
    let mut copies := #[]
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
        unless sameTheorem base copy && sameTheorem base active do
          throwError "Inconsistent proof of {n} in {owner} and {m}"
        verified := verified.push (m, n)
        copies := copies.push (n.toString, owner.toString)
    out.putStrLn (Json.mkObj [
      ("module", toJson m.toString),
      ("owned", toJson (owned.qsort (· < ·))),
      ("copies", toJson (copies.qsort (·.1 < ·.1)))]).compress
  out.flush
  return verified

def inspect (projects : Array Name) : MetaM Unit := do
  discard <| verifiedCopies projects

end Lath.Origins
