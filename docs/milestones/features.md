# Feature milestones for Lath

The immediate goal is [OpenAI and Anthropic proof reproduction](formal-math.md).
The first editor goal is to finish a proof step from the editor while
retaining the author's choice of evidence. The following milestones extend
what authors can express, import, edit and publish. All examples below
describe proposed behavior. See the [current commands](../specification/toolchain.md)
and [grammar](../specification/grammar.toml) for what works today.

Use `python3 tools/roadmap.py --features` for the task order and
`python3 tools/roadmap.py --task ID` for each acceptance test. The
[ledger](tasks.toml) holds progress. A later milestone can start when its
own dependencies are ready. None requires a release candidate.

After v0.14, the [research milestones](research.md) develop a complete
article from its first reusable lemma to a second edition that a reader
can recheck offline. See the [full sequence](../../ROADMAP.md#next-feature-milestones).

## v0.9 · Choose a proof step in the editor

The [current prove operation](../specification/actions.md#prove-one-step)
replays the first complete candidate. Sometimes the author needs the
second one, even when the two statements are identical.

```text
lemma keep
  let P : Prop
  assume h : P
  assume k : P
  show P
proof
  by ?reason
end
```

1. **H01 — Compare reasons.** At `?reason`, list `h` and `k` with their
   source locations. Show which facts each candidate uses and what
   remains open. Let the author select `k` in a read-only trial. Bind the
   selection to the source revision and the identity of the premise.
2. **H02 — Review an edit.** Offer the same choices as [editor code actions](../specification/lsp.md#choose-a-reason).
   Preview the one change from `by ?reason` to `by k`. On approval, return
   a versioned buffer edit. Recheck the whole manuscript after the change.

**Demo.** Select `k` and inspect the checked Lean term to confirm the
second binder was used. Repeat with `k` deleted after opening the menu.
The stale action must leave the buffer untouched. In a second example,
remove `0 < v` from the [product proof](../specification/derivations.md).
Show the unsolved premise and leave the proof open.

## v0.10 · Rewrite a calculation one step at a time

**W01 — [Directed equality](../specification/directed-equality.md).** Given `h : x = y`, select the second `x`
in `x + x` to derive `x + y`. Show the direction, highlighted occurrence,
source equality and resulting expression. Support the reverse direction.
Request an explicit choice when the target is ambiguous. Preserve the
original theorem and reject a substitution that captures a binder.

**W02 — Explain simplification.** Offer a bounded sequence using the
additive and multiplicative identities on ℕ and ℝ. Show each equality
and permit a shorter prefix. Reuse the occurrence selection from W01.
Leave a visible residual goal when the budget runs out.

**Demo.** Turn `(x + 0) * 1` into `x` in two inspectable links. Replay
the links in Lean, export and reimport them. Replacing the last factor
by `0` must withdraw that suggestion for an arbitrary `x`. This covers
a bounded part of O02. General arithmetic automation stays separate.

## v0.11 · Calculate with integers and rationals

**M01 — Integers.** Add ℤ, unary minus, subtraction on ℤ and ℕ and an
explicit embedding from ℕ. Compare `2 - 5` over ℤ and truncated subtraction over ℕ.
Show the resolved domain in diagnostics, the rendered paper and Lean.

**M02 — Rationals.** Add ℚ, exact fractions and explicit embeddings
from ℤ. Retain each written fraction alongside its exact value. Expose
a nonzero denominator obligation for cancellation. Avoid floating point
throughout parsing, comparison and rendering.

**Demo.** Check `2 - 5 = -3` over ℤ and `1/3 + 1/6 = 1/2` over ℚ.
Export and import both with the same types. Keep `x / x = 1` open for
arbitrary rational `x` until the proof supplies `x ≠ 0`.

## v0.12 · Keep the structure of a Lean proof

**L01 — Local facts.** Extend the [restricted importer](../specification/lean-import.md)
to read a typed local `have` with an admitted proof term, followed by
`exact` or a calculation. Preserve its scope, location and use in later
steps. Point to the first unsupported construct and retain its source.

**L02 — Named premises.** Extend [mathematical readings](../specification/readings.md)
to name the actual premise when the default choice would use a different
one. Keep the explicit term when the available wording loses information.

**Demo.** Import `h k : a = b` with `have rev : b = a := Eq.symm k` and
`exact rev`. The Lath proof must name the local fact and retain `k`
through re-export. Swapping `k` for `h` must be visible in the evidence
comparison even though the theorem still holds.

## v0.13 · Edit a proof across modules

**J01 — Find definitions and uses.** Extend the [standalone editor](../specification/lsp.md)
with an explicitly opened, locked project. Resolve definitions, references
and hover information by declaration identity. Preserve standalone use
and keep private declarations out of other modules.

**J02 — Preview the impact of a change.** Overlay unsaved buffers on the
locked project in memory. Show the affected claims and their dependency
paths. Discard late replies and restore the disk snapshot on close.

**Demo.** Open the [four-file example](../specification/project-conversion.md).
Navigate from `conclusion` to `selected`, then to `fixed`. Replace
`by inner` with `by ?reason` in [Seed.lath](../../crates/lath/examples/project_conversion/Seed.lath)
without saving. The dependent proof loses its previous verdict, the
unrelated package retains its result, and closing the buffer restores the
original view. Compare with a clean check of each snapshot.

## v0.14 · Read the paper and follow the proof

**O05 — Offline HTML.** Render the same linked paper tree as LaTeX.
Navigate by keyboard from a displayed theorem to its hypotheses, proof,
citations and exact source. Give every proof state a text label.

**O09 — Live preview.** Connect the preview to the project snapshot.
Follow links in both directions between a claim and the lemmas it uses.
Display conditional assumptions and open goals alongside the claim.

**Demo.** Open the paper offline. Introduce a hole in a cited lemma, then
restore it. Check the source, graph and paper agree on the affected claims
after each edit. Interrupt verification and confirm no old success label
survives. The source and lockfiles must remain unchanged.

## What completes a feature

Demonstrate the workflow above and pass the tests in its ledger rows.
For each new mathematical form, pair the examples with directly written
Lean targets and mutations. Check the statement, proof dependencies and
axioms as well as kernel acceptance. Keep trial edits reversible and
preserve unrelated bytes. Share services across the CLI, editor and agent.
Record the tested revision and evidence using the [ledger rules](README.md#operating-the-ledger).
