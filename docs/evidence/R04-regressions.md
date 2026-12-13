# R04 proof replay regressions

The first differential run found four proof mismatches in 26 public
manuscripts. All 26 had passed Lean. The two failures below each affected
both the `benchmarks/fixtures/explicit/` and `examples/` spellings. In all
four, the theorem type and collected axioms matched the reference. The
comparison kept the complete elaborated proof, including its dependencies.

## A redundant witness binding

Input IDs `explicit/larger` and `examples/larger`. The reference translates
`choose x + 1` to `refine ⟨x + 1, ?_⟩`. The first Rust translation introduced
a local definition for a witness that no later step names. Immediately
under the outer lambda of `explicit/larger`, the expected Core node 97 was
an application with function 34 and argument 96. The candidate's node 99
was a `let` with type 0, value 21 and body 98. Direct dependencies matched.
The fixed emitter uses the direct witness when the resolved proof has no
later reference to the introduced name. It keeps a local definition when
the witness is used by name.

## The wrong eliminator for the reference proof

Input IDs `explicit/split_bound` and `examples/split_bound`. The reference
uses `rcases lt_or_eq_of_le hab with hlt | heq`. The first Rust translation
applied `Or.elim` and introduced two branch binders. In the Core body of
`explicit/split_bound`, after five lambda bodies and six function edges,
constant node 17 was `Or.casesOn` in the reference and `Or.elim` in the
candidate. The reference alone had direct dependencies `Or` and
`Or.casesOn`. The candidate alone depended directly on `Or.elim`.
The fixed emitter uses the reference's case analysis for this order split.

## Reproduce the original mismatches

Run the following from the repository root with the pinned Lean worker
provisioned. This rechecks the two original generated programs against
the public Lath inputs. It needs no old binary or saved worker replies.
The two output digests per declaration are the reference and original
candidate proof digests in that order. The lists contain each side's
exclusive direct dependencies.

```sh
python3 -B - <<'PY'
from tests.qualification_explicit import ROOT, LeanWorker, core, verify

old = {
    "larger": """import Mathlib.Data.Real.Basic

theorem «larger» : (∀ («x» : ℝ), (∃ («y» : ℝ), («x» < «y»))) := by
  intro «x»
  let «y» : ℝ := («x» + (1 : ℝ))
  apply _root_.Exists.intro «y»
  calc
    «x» < («x» + (1 : ℝ)) := _root_.lt_add_one «x»
""",
    "split_bound": """import Mathlib.Data.Real.Basic

theorem «split_bound» : (∀ («a» : ℝ) («b» : ℝ) («c» : ℝ) («hab» : («a» ≤ «b»)) («hbc» : («b» < «c»)), («a» < «c»)) := by
  intro «a» «b» «c» «hab» «hbc»
  apply _root_.Or.elim (_root_.lt_or_eq_of_le «hab»)
  · intro «hlt»
    calc
      «a» < «b» := «hlt»
      _ < «c» := «hbc»
  · intro «heq»
    calc
      «a» = «b» := «heq»
      _ < «c» := «hbc»
""",
}

def digest(row, field):
    return core(row[field], row["instances"][field])

with LeanWorker(timeout=180) as worker:
    for name, code in old.items():
        src = ROOT / f"benchmarks/fixtures/explicit/{name}.lath"
        reference = verify(src.read_bytes().decode(), backend=worker)
        earlier = worker.request("verify", {"names": [name], "code": code})
        assert reference["verified"] and earlier["status"] == "accepted"
        expected, = reference["lean"]["declarations"]
        actual, = earlier["declarations"]
        assert digest(expected, "typeExpr") == digest(actual, "typeExpr")
        assert digest(expected, "bodyExpr") != digest(actual, "bodyExpr")
        assert expected["axioms"] == actual["axioms"]
        print(name, digest(expected, "bodyExpr"), digest(actual, "bodyExpr"))
        for a, b in ((expected, actual), (actual, expected)):
            print(sorted(set(a["dependencies"]) - set(b["dependencies"])))
PY
```

Use `python3 tools/qualify.py run R04` with a freshly built release
`explicit_probe` to check the current translation. The suite compares
the same Core and dependency fields for all four input IDs.
