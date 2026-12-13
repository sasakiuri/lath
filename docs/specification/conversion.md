# Checking an explicit conversion

The Linux Rust service compares complete, standalone manuscripts. A
conversion must preserve the actual evidence for every declaration.
Proving the same proposition with a different hypothesis can fail this
check even when Lean accepts both proofs.

## Example

Consider the following [admissible Lean input](lean-import.md).

```lean
import Mathlib.Data.Real.Basic

theorem pick (P : Prop) (h k : P) : P := h
```

The corresponding Lath manuscript is

```text
theorem pick
  let P : Prop
  assume h : P
  assume k : P
  show P
proof
  by h
end
```

The final `h` selects the first hypothesis. In the checked body it has
de Bruijn index 1 under the binders `P`, `h`, `k`. Replacing `by h` with
`by k` selects index 0. The statement is unchanged. The comparison
reports a difference in the proof body and withholds conversion credit.

Use a provisioned [worker](../rust-worker.md) and a nonempty source unit.
All checking operations in [`lath_preview::conversion`](../../crates/lath/src/conversion.rs)
return JSON values. They accept UTF-8 source strings.

| Operation | Input and checks |
| --- | --- |
| `from_lean(&mut worker, source, unit)` | Check the Lean original before reconstruction. Recover a Lath manuscript and verify the proof it emits. |
| `compare(&mut worker, source, unit, candidate_lath)` | Start from the same Lean original. Check a caller's proposed Lath reconstruction against it using the same evidence comparison. |
| `from_lath(&mut worker, source, unit)` | Verify the Lath original, import its actual emitted Lean program, reconstruct Lath from that import and verify the reconstruction. |
| `recover(&report)` | Return the exact original string or an archive integrity error. This operation never starts Lean or certifies a claim. |

## Representation and credit

Read `class` together with `status`. Only `status = converted` with
`converted` and `verified` both true gives credit for the whole document.

| Class | Example | Meaning |
| --- | --- | --- |
| `natural` | `pick` above | The checked Lath rendering uses ordinary mathematical steps. |
| `structured` | `theorem reverseEq (a b : ℕ) (h : a = b) : b = a := Eq.symm h` | The rendering preserves an explicit application such as `by Lean Eq.symm h` or a supported library reference. Inspect the exact term and bindings. |
| `opaque` | `theorem baseCase : True := True.intro` | The importer can check this declaration, but the Lath catalog lacks a truth literal. Preserve the input, environment, available evidence, location and reason. Set `status = retained` and `dependsOnRetainedSource = true`. |
| `unsupported` | A valid declaration followed by `#eval` | Whole-document admission fails. Refuse submission and keep the diagnostic and source bytes. A valid prefix confers no credit. |

A single explicit application makes a successful reconstruction
structured. One retained declaration prevents conversion of the entire
unit. Never drop a declaration, invent a replacement proposition, splice
retained fragments into a generated program or grant partial credit.
Failure before classification can also leave `class = unsupported`.
Inspect `status` for the actual outcome.

* `rejected` covers a failed source, proof or audit check.
* `incomplete` preserves an open manuscript such as a named hole.
* `mismatch` records different evidence or a changed inventory, even
  when each endpoint passes the kernel.
* `unavailable` withholds the result when current evidence is missing,
  including a closed worker.

The standalone [explicit compiler](explicit.md) can verify manuscripts
whose generated Lean lies outside the restricted import grammar. For
example, the emitter can use fully qualified library constants or
quantified hypothesis groups. A successful original check remains visible
in `original`. Failure to admit the generated Lean leaves the conversion
opaque. A private declaration also requires retention when reverse import
would lose its visibility.

A standalone conversion has no Lean representation for paper items
(headings, prose, displayed equations, references and bibliographic
links) or module directives. After successful source resolution, both
`from_lath` and `compare` check for these items before emitting any Lean
for the manuscript. The entire conversion becomes `retained` with class
`opaque`. Each `conversion.unrepresented` diagnostic gives the item kind,
form, syntax origin, Lath revision and half-open byte range. In a
`compare` report that range addresses the candidate in `lath`. The
already checked Lean input stays in `source`. For example, a title
immediately before a definition prevents conversion even when the
definition alone would pass. Ordinary comments remain archived trivia.

## Interpreting the evidence

1. For Lean input, complete the [import preflight](lean-import.md) and
   check the original in the pinned environment. For Lath input, first
   run the explicit compiler's independent comparison and replay. Then
   run the same import checks on the generated Lean and compare its
   checked evidence with the original export.
2. Build `lowLevel` version 1 from the checked import. Retain declarations
   in order. A declaration pairs `sourceKind`, `span`, `typeSpan`,
   `bodySpan` and ordered `provenance` with the corresponding kernel
   declaration. Its [layout](../../crates/lath/src/conversion/surface.rs)
   records parameter groups with domains and premise roles, the result
   tokens and each proof step's kind, tokens and byte span.
3. Follow `typeExpr` and `bodyExpr` from their graph roots. Application
   nodes link functions to ordered arguments, including implicit inputs.
   Binder indices resolve local uses. Inspect the selected constants,
   levels and instance positions, including the operand of `Nat.cast`.
   Distinguish a definition body from a proof by the checked kind. A
   source `lemma` has kernel kind `theorem`. Keep auxiliary proof evidence,
   ownership and the transitive inventories alongside the declarations.
4. Recover terms from the validated layout, preserving order, grouping,
   case alternatives, induction branches and calculation links. A direct
   proof name can become `by h`. A nested `Eq.symm (Eq.symm h)` must
   retain both applications. Lean's `rfl` tactic and its `rfl` term can
   produce different constants. The reconstruction can expose
   `by Lean Eq.refl _` for the tactic and `by Lean rfl` for the term.
5. Reparse the recovered Lath with the shared resolver and run full
   [independent target comparison](correspondence.md), [dependency audit](audit.md)
   and explicit proof replay. Compare the original and regenerated Core
   types and bodies, including those of lifted proofs. Require matching
   ordered declaration identities, dependencies, actual axioms and
   closure graphs. Structural comparison allows bound-name changes and
   graph sharing. A changed premise, cast placement, definition value or
   proof operand remains significant.

Every comparison requires distinct ordered replies in the same live
worker session. Each request uses a fresh command state. A diagnostic can
name a declaration, graph path, source span and differing fragments.
All ranges are half-open UTF-8 byte offsets. A range on an imported
declaration addresses the Lean text. Errors during reverse import retain
the generated position and refer back to the smallest enclosing Lath
origin when available.

## Archive contract

A version 1 record keeps the authoritative `language`, `source`, `unit`,
source SHA-256 `revision` and the importer's pinned `environment`. Keep
the complete report with its diagnostics. The `identity` checksum covers
the compact JSON array of version, language, revision, unit and environment,
in that order, with sorted object keys. Recovery checks the source digest,
checksum and matching original identity. A checksum provides no authority
to trust or execute an archive. Check the original input again for every
new conversion.

The `lean` and `lath` fields hold the original or produced text of each
language when available. `reconstructed` is the proposed Lath rendering.
The `original` field retains the input checker report, `import` the reverse
import for a Lath input, and `replay` the explicit reconstruction check.
A missing stage stays null. Inspect `fidelity` separately for byte recovery,
comments, proof structure and natural wording. Exact recovery includes
comments, Unicode, CRLF and a missing final newline. A regenerated
rendering need not reproduce the original layout or comments.

## Public checks

From a provisioned checkout run `make backend` and then
`python3 tools/qualify.py run T02`. The [suite](../../tests/qualification_conversion.py)
checks the [shared import corpus](../../crates/lath/tests/common/lean_inputs.rs),
[explicit manuscripts](../../crates/lath/tests/common/explicit_inputs.rs),
legacy rejection fixtures and [live comparisons](../../crates/lath/tests/conversion.rs).
Accepted requests bracket the unsupported inputs. Consecutive request IDs
show that no unsupported command reached the worker.

The separate [public Mathlib sample](../mathlib-sample.md) checks only
admission of the ten listed declaration ranges. Verify the hashes of all
five pinned source files, prefix the one permitted import and run the
inert inspector. The report lists each rejection and byte offset relative
to the declaration range. All ten inputs exceed the standalone grammar.
The inspector executes no sample code. These results do not establish
conversion of a generic declaration in its original module or license a
specialization to an easier domain.
