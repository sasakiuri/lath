# Explaining a proof step

The Rust preview exposes two entry points in
[`lath_preview::completion`](../../crates/lath/src/completion.rs).
Call `inspect(source, unit, budget)` to see a local candidate.
Call `verify(&mut worker, source, unit, budget)` to check the entire
original manuscript. Each call takes a fresh UTF-8 document and a nonempty
unit name. Neither accepts a saved result, proof term or verdict.

Consider the following application.

```text
lemma increase
  let x, y : ℝ
  assume h : 0 < y
  show x < x + y
proof
  by adding a positive quantity
end
```

The condition is the strict comparison `0 < y`. The chosen proof has
rule `local`, term `«h»` and the identity of the assumption in this
context. Change that assumption to `y < 0` and the original goal remains
open. The failed step displays the attempted condition and the premises
actually in scope. It cannot introduce a new assumption.

## Reading the report

Version 1 adds an object called `completion` to the
[derivation report](derivations.md). Keep the outer `revision` (SHA-256
of the source bytes) and `unit` with the report. All spans are half-open
UTF-8 byte ranges. `completion.source` covers the whole original input.
A syntax error can leave both inventories empty. Consult the outer
diagnostics for the cause.

### Obligations

`entries` follows `resolution.obligations` in order. Each entry contains
the `step` and nullable `reason` MIR identities, obligation `name`, typed
`goal`, ordered `context`, scoped `premises` and owning `declaration` name.
`source` covers the step. `origin` covers its reason or, for an implicit
reason, the step itself. `generated` is the corresponding span in
`emission.code` if emission succeeded. A shared span can cover several
lines of generated proof. The premise map can include previously declared
theorems available to an explicit citation. Automatic fact lookup tries
local entries in `context` order. A premise can appear reduced in the
trace, for example after unfolding a local definition. A supplied
`since` premise carries the step ID on the conclusion's trace.

| Field | Interpretation |
| --- | --- |
| `trace` | Zero-based derivation index, null for explicit steps or before search. |
| `term` | Inferred Lean proof term or the emitted text of a written reason. Null if neither is available. |
| `conditions` | Ordered immediate inputs to the root inference. Follow their indices in the trace for nested subproofs. An empty list indicates no recorded inference inputs. Explicit reasons retain their own generated evidence. |
| `blockedOn` | First unsolved direct premise recorded during an unresolved inference, when available. Other paths may use different premises. Failure establishes neither necessity nor falsity. Temporary assumptions remain local. A disconnected chain or a pre-search error may identify no single premise. |
| `residual` | The typed goal when no term was produced. A candidate term clears this local field even while the whole proof awaits checking. |
| `status` | `unattempted` without a term or trace, `failed` on an inference error, `candidate` with a term awaiting whole-document verification, `checked` only after it succeeds. |

Each entry gives the requested `budget` and actual `work` in
[search units](derivations.md). Pass 512 for the default. Bounds from 0
through 4096 are accepted. A larger value prevents planning. Exhaustion
leaves the proof incomplete. The premise and conclusion of a `since`
step share a bound. The second row counts work from the first. The
document total sums the final count per distinct step. Explicit evidence
and unattempted steps consume no search units.

### Checked declarations

Only an outer `state` of `verified` with `verified` true and
`completion.evidence` equal to `checked` confers proof credit. Both
kernel runs must agree with the independent baseline and pass the
[closure audit](audit.md). Broken trace links, incomplete origin maps or
missing checked evidence withhold credit and report
`completion.incomplete_evidence`.

Each row in `declarations` has an MIR `id`, a `name` and its `source`
range, including any visibility modifier. Checked rows supply the fields
below. The facts describe the full declaration, including its type and
proof. An individual inference does not establish which axioms the other
steps used.

- `index` locates the declaration in both `first.result.declarations`
  and `second.result.declarations`. `term` is its `bodyExpr` root index.
- `instances.typeExpr` and `instances.bodyExpr` list the application node
  indices with instance-implicit arguments in each Core graph. Follow the
  argument edges to inspect Lean's choices.
- `dependencies` and `axioms` give the audited transitive inventories.

When proof evidence is unavailable, these fields are null and
`completion.evidence` is `unavailable`. An audited empty array means the
inventory is known to be empty. A cancelled check, earlier local success
or partially checked document cannot supply a checked declaration.

## Public replay

After provisioning the pinned tools and dependencies, run from the root.

```sh
make backend
cargo build --locked --offline --release --example completion_probe
python3 tools/qualify.py run N03
```

The probe takes `compile` or `verify` and reads a nonempty JSON array of
objects containing only `source`, `unit` and `budget`. The suite tests
each method against an independently stated Lean example, a changed goal
and separate removal and replacement of every required premise. It also
checks explicit choices, guided reasoning, cancellation and work limits.
