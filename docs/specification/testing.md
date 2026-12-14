# Mathematical tests

Use `test` to compare a fixed inventory with explicit expectations. A test
can pass because a proposed proof was rejected at the intended location.
The run and every case therefore carry `verified: false`, even when their
evidence includes a checked proof. Finite samples establish only the
observed instances. Use [verification](service.md) to check a manuscript
and [release qualification](../evaluation.md) to evaluate a distribution.

## Invocation and selection

```sh
lath-preview test examples/strict_bound.lath
lath-preview test Study --json
lath-preview test Study/Main.lath --root Study --budget 512 --json
```

Use `test PATH [--root ROOT] [--budget N] [--snapshot HEX] [--json]`.
The operation runs offline on provisioned
inputs. It never updates a lock, writes a source file or records a new
expectation. The [service protocol](service.md) adds the read-only method
`test` in v2. The v1 method list is unchanged.

```json
{"version":2,"id":8,"method":"test","params":{"unit":"Main.lath","source":"lemma selfEqual\n  let n : ℕ\n  show n = n\nproof\n  by reflexivity\nend\n"}}
```

Pass `source` and optionally `unit` (default `Main.lath`), `revision`,
`snapshot` and `budget`. Only a session started with `--root` can read
a project. In that session supply the exact relative `.lath` unit and
its entire source. Preconditions bind the source revision and the
[project snapshot](project.md). The effective search budget is 0 through
4096 per step, with a default of 512. An explicit override enters the
snapshot. A changed input invalidates the run.

- **Standalone file or unbound source.** Derive a `proof` case for every
  declaration in source order, keyed by local name. Check the whole
  manuscript together. Each pass requires the complete document audit and
  that declaration's evidence. A failing document cannot give individual
  declarations credit. The common report is in `result.document`.
- **Project root or file in a project.** Resolve the same locked project,
  validate its graph and select the same inventory from either entry point.
  Without `test.cases`, derive a `proof` case for every linked declaration
  in module order and then source order, including dependencies. IDs are
  package-qualified. Match the fresh checking names to the original
  declarations through the recorded origins. Check each
  [claim projection](typesetting.md) and its
  required predecessors without authorizing any extra axioms. A conjecture,
  unresolved obligation or dependence on a user axiom prevents a pass.
- **Declared project cases.** Put distinct relative paths in the root
  manifest. This selects precisely those cases in file order, then array
  order. Each case supplies a self-contained mathematical input. It cannot
  consult a previous case, refer implicitly to the project's declarations,
  set policy, launch commands or submit a worker verdict. The project still
  needs a manuscript and a current lock. The root's captured case bytes
  participate in the snapshot.

```toml
[test]
cases = ["tests/checks.json"]
```

## Case files

A file is a UTF-8 JSON object with exactly `version` (integer 1) and
`cases` (a nonempty array). The [passing](../../tests/mathematical/pass.json)
and [failing](../../tests/mathematical/fail.json) inventories illustrate
all nine classes. Select one of those files at a time because they share
case IDs. This smaller inventory tests a handwritten polynomial
expectation and a witness that refutes a universal statement.

```json
{
  "version": 1,
  "cases": [
    {"id": "squarePlusOne", "class": "property",
     "definition": "define f(n : ℕ) : ℕ = n * n + 1",
     "generator": "splitmix64-v1", "seed": 42, "count": 4, "upper": 7,
     "coefficients": [1, 0, 1]},
    {"id": "ten", "class": "counterexample",
     "claim": "∀ n : ℕ, ¬(n * n + 1 = 10)", "witness": 3}
  ]
}
```

Every case has a string `id` and a case-sensitive string `class`, plus
exactly the fields specified below. Use unique IDs across all selected
files, each nonempty, trimmed, free of control characters and at most
512 UTF-8 bytes. Reject duplicate JSON keys, NUL characters, `skip` and
`skipped` even when false, unknown fields, missing inputs and invalid
types. Use unsigned 64-bit integer tokens for numbers in case files.
Select at most 256 declared cases in total.
The [project limits](project.md) include 4 MiB per input file. All names
used to select declarations must be distinct, nonempty and in source
order. Byte spans are half-open `[start,end]` pairs on UTF-8 boundaries
in the decoded source, preserving CRLF and comments.

### Proof and rejection

- `proof` takes `source` and `names`. Require the complete ordered declaration
  list and a verified Lath manuscript. Retain the raw completion report.
  A checked proof requires independent claim comparison, both accepted
  kernel runs, matching declarations and audited transitive inventories.
- `rejection` takes `source`, `stage`, `code` and `span`. Determine the first
  failing stage independently. Use `parse` for syntax, `resolve` for MIR
  diagnostics including named holes, `completion` for local derivation or
  emission failures, and `verify` for failures after local success. Require
  exactly one error with the expected stage, diagnostic code and byte range,
  and a rejected or incomplete result. A point offset gives `[n,n]`.
  An unmapped code on a nested worker error uses `proof.rejected`. Warnings,
  missing locations and backend failures cannot satisfy the expectation.
  Retain the located report even on disagreement.

### Arithmetic observations

Both arithmetic classes use natural literals, one variable, addition,
multiplication, squaring and optional `ℕ` annotations. Use at most 4096
bytes and 64 syntax tree nodes per input, term depth at most 16 with the
root at depth zero, and non-library identifiers of at most 128 bytes.
Comments and additional commands are forbidden. Literals, seeds, witnesses,
coefficients and intermediate arithmetic values must fit unsigned 64-bit
integers. Arithmetic overflow invalidates a case.

- `counterexample` takes a single-line `claim` of the form
  `∀ n : ℕ, ¬(left = right)` and a `witness`. The variable must occur.
  The names `atWitness`, `alleged`, `conflict` and `refutation` are reserved
  for this check. Evaluate both sides at the witness. Require equality,
  a checked equality lemma, specialization at that witness and a checked
  contradiction using the lemma. Compare the generated Lath proof with a
  separately rendered Lean baseline. Keep both inputs, the report, the two
  values and the refutation outcome. The example above gives 10 on both
  sides at 3. A failed search supplies no counterexample.
- `property` takes a unary natural-number `definition`, `generator` set to
  `splitmix64-v1`, `seed`, `count` from 1 to 32, inclusive `upper` from 0
  to 1023, and 1 to 9 `coefficients` in ascending degree order. Distinguish
  function and parameter names and reserve the function prefix `LathSample`.
  Require `count ≤ upper + 1`. Start with the ordered integers 0 through
  `upper`. For each index `i` from zero through `count - 1`, advance
  SplitMix64 from the seed using its standard wrapping arithmetic and
  swap `i` with `i + next % (upper + 1 - i)`. Take the first `count` values
  in order. Seed 42 in the example gives 5, 6, 2, 7. Compare the definition
  at each point with the supplied polynomial evaluated by Horner's rule.
  Check the actual values as separate equalities against the definition,
  even for disagreements. Report the expected and observed samples,
  `samplesChecked`, all `disagreements` and `scope: "finite"`. Passing
  requires all checks and no disagreements.

### Conversion and comparison

- `roundTrip` takes `source`, `language` (`lean` or `lath`), `expectedClass`
  (`natural` or `structured`) and `names`. Use the
  [mathematical reading](readings.md) and retain the complete conversion
  archive. Require exact recovery of the input, a checked Lean import,
  matching typed intermediate declarations, helper evidence and transitive
  inventories, and a checked replay of the reconstructed Lath. For a Lath
  start also check the original proof and the imported presentation of its
  emission. Compare the ordered names, class, agreement and fidelity. Bytes
  and comments are archived, proof structure is checked, and
  `naturalWording` is true exactly for `natural`. Retained or unsupported
  input cannot pass.
- `axiomDependency` takes `original`, `candidate` and `expected`. Both Lath
  manuscripts must pass the audit and preserve claims and definitions.
  Compare four complete nonempty maps keyed by declaration, including
  lifted helpers. Each entry of `before` and `after` has `axioms` and
  `dependencies`. Each entry of `axiomDelta` and `dependencyDelta` has
  `added` and `removed`. Use strictly sorted arrays of names, including
  explicit empty arrays. Missing evidence cannot stand for an empty set.
- `semanticPreservation` takes `original`, `candidate` and a nonempty
  `mutations` array. The independently frozen declarations must agree with
  the verified candidate. Each mutation has a distinct `source` and a
  nonempty ordered `differences` array of objects with `declaration` and
  `code` (`claim.changed` or `definition.changed`). Require the mutant to
  verify independently and then fail the typed comparison with exactly
  those differences. Preserve the checked original, candidate, independent
  outcomes and the mismatch paths and values.
- `regression` takes `failure`, `corrected` and `expected`. Specify
  `expected.state` as `incomplete` or `rejected` and supply the complete
  nonempty ordered `expected.diagnostics` array of `{code, span}` objects
  for the failing Lath source. Use the same source ranges and nested
  error codes as for `rejection`. Keep warnings in the raw report.
  The corrected proof must verify while
  preserving the independently interpreted original claim and definitions.
  Keep both reports. Changing the problem cannot repair a regression.

### Performance

`performance` takes `source`, `names`, `terms`, `samples` from 1 to 100 and
`maxNs` from 1 to 60,000,000,000. Supply a nonempty ordered list of exact
expected completion terms. Each sample times one fresh local
`completion.inspect` of the manuscript with the effective budget, excluding
worker startup, kernel replay, result validation and output serialization.
Check every sample against the supplied inventory, terms and input revision.
Require complete resolution, no diagnostics, candidate terms without
residual goals, and elapsed nanoseconds at most `maxNs` for each sample.
The observation includes `correct` and `withinBudget`. Evidence includes
the budget, revision, raw `timingsNs` array, zero-based sample records and
the full outputs keyed by content digest. Identical outputs are stored once.
Timing a candidate gives it no proof status.

For `rejection`, `roundTrip` and `performance` the source limit is 65,536
UTF-8 bytes. For the three pairwise comparisons each manuscript is limited
to 4 MiB. All manuscripts must contain non-whitespace text.

## Reports and failure handling

`--json` returns the [v2 envelope](service.schema.json) with one version 1
`result` for a completed inventory. Its `revision` is the selected file's
revision or the snapshot for a directory. `count` must equal the number
of unique entries in `cases`. Each entry preserves `id`, `class`, `file`,
`input`, `expected`, `observed`, `evidence`, `diagnostics`, three digests,
`status`, `exitCode`, `passed` and `verified`. A missing observation due
to a case input fault has null expectations and observations with the
fault in `evidence.error`. For an unavailable observation an
`unavailable: true` flag may also appear.

| Exit | Case status and run state | Meaning |
| --- | --- | --- |
| 0 | `passed` | Every selected observation met its expectation. |
| 1 | `failed` | A mathematical outcome, measurement or diagnostic disagreed with the expectation. |
| 2 | `invalid` | A case has an unknown class or invalid class-specific inputs. |
| 3 | `unavailable` | The required service or evidence was unavailable. |

Use the highest applicable code. **Only `test` can return a complete case
inventory with exit 2 and `error: null`.** Continue through all identified
cases when an individual case is invalid. Keep each nonpassing case's
diagnostic with its ID and file. A matched rejection is a passing case
whose proof diagnostic remains in the evidence.

Failures before an inventory can be established return `result: null` and
an envelope error. Examples include `test.missing`, `test.empty`,
`test.duplicate`, `test.skipped`, `test.limit` and `test.invalid` for
malformed file or identity data. A project without manuscripts returns
`package.empty` with a null snapshot and null revisions. An explicit stale
precondition takes precedence and returns `edit.conflict` with the same
null identity. Every non-null snapshot has a nonempty revision map.
A stale snapshot, an invalid lock
or a revoked worker also prevents publication of a passing result.
The service's 32 MiB JSON Lines limit includes LF. Oversize reports fail
with `response.limit` instead of publishing partial evidence.

Without `--json`, each case occupies one tab-separated line containing
its status, JSON class string, JSON ID string and complete JSON record.
An optional `document` line holds the standalone proof. Each `diagnostic`
line holds one envelope diagnostic. The final `summary` line carries the
exit code, case count and JSON snapshot value.

### Reproducing the digests

Use lowercase SHA-256. For JSON, serialize compact UTF-8 with sorted
object keys, original array order and no trailing newline.

- `fileSha256` hashes the exact case file or manuscript bytes.
- `inputSha256` hashes the complete declared JSON row including `id` and
  `class`. The reply's `input` omits these two fields. For a derived case
  hash its `input` object containing `declaration` and `revision` directly.
- `evidenceSha256` hashes the evidence after the exclusions below. Apply
  the same rules to `documentSha256` for a standalone report.

Traverse arrays and objects recursively on a copy. Omit the unsigned
`id` of a v2 worker request with a string `method` and object `params`.
Omit the `timingsNs` field only in these two records.

1. A `completion.inspect` workload has a nonempty array of unsigned times.
2. A Lean result with a string `status` and a `declarations` array has
   exactly three unsigned times in that field, keyed by `elaboration`,
   `audit` and `search`. The same clock exclusion applies to an early
   `rejected` or `audit_failed` result with no `declarations` field and a
   nonempty `diagnostics` array.

Keep declaration names (including any declaration named `timingsNs`),
references, diagnostic IDs, seeds, outputs and the results of budget
comparisons. Publish the unmodified measurements and requests. Digests
allow reports to be compared. They grant no authority to reuse a verdict.
