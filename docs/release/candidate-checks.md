# Candidate preparation on public inputs

These checks are development tools for the remaining qualification work.
They do not register a suite, score a blind case or authorize a release.
Read the [ledger](../milestones/tasks.toml), [decision rule](v1.0.0.md)
and [evaluation plan](../evaluation.md) first. Use clean worktrees with
the approved tools and keep outputs outside the checkout.

## Q04 public inventory

Run `python3 -m tools.candidate "$PREFIX"` against the
[locked install](rebuilding.md). Exit 3 means at least one public
prerequisite is unfinished or unregistered. The summary lists the
standalone checks and registered cases by task. The inventory includes
every tracked source, the installed directory and file records and
the transitive Q04 prerequisites. It requires the installed host and
checksum list to match the recipe. The two snapshots around inspection
check input stability only.

After provisioning all tools, save the canonical bytes of both inventories
before running any suite. Use fresh output paths outside the checkout.

```python
from tools.candidate import encode, public_binaries, snapshot

inputs = snapshot(prefix)
initial_binaries = public_binaries(inputs["matrix"])
with source_path.open("xb") as stream:
    stream.write(encode(inputs))
with binaries_path.open("xb") as stream:
    stream.write(encode(initial_binaries))
```

The second inventory hashes every registered suite's local artifacts and
executables, including the development host outside the installed tree.
It does not count an unregistered prerequisite as covered.
Keep both inventories with the transcript. Call
`readonly(before, after)` on the snapshots around each read-only workflow.
Compare `initial_binaries` with a fresh `public_binaries(inputs["matrix"])`
using the same function, including on failure. Do not share mutable
build outputs between concurrent commands.
Include each project's working sources, configuration and lockfiles in
the per-workflow comparisons even when outside the checkout. Capture all
commands, exits, logs and findings. Run `make check-all`, every standalone
check and every reviewed public suite. Never execute strings from task
data. Use `verify_matrix(inputs, reports, pins, initial_binaries)` with raw report bytes
and separately trusted SHA-256 values indexed by registered prerequisite.
It checks each report against the initial hashes and the live checkout,
then checks the provisioned binaries again.
Missing registrations fail. Standalone transcripts, installed command
coverage, input comparisons and zero unresolved correctness defects still
need separate review.

Run installation checks serially. For Q01 and A05, use the following
wrapper with a new report path for each attempt. It invokes exactly the
registered command and compares the checkout and reference install on
both sides of the run. Capture stderr separately.

```sh
python3 -m tools.candidate "$PREFIX" --walkthrough Q01 > "$REPORT"
```

Use the same temporary root and user for this wrapper and the two-build
replay. Both acquire the same nonblocking advisory lock. A competing
invocation stops before creating another installation. Direct calls to
the suite runner and other users or temporary roots do not share this
guard. The wrapper checks available blocks and inodes for one tree
using its actual file sizes and the destination fragment size. Allow
additional headroom for the build, staging, metadata and transcripts.
The check reserves no storage. Never replace a failed run or count
any partial output. Recheck a successful report on its source revision.

Exercise the substitution and split checks with public fixtures at Q04.
Keep blind inputs and independent answers outside development.

## C01 comparison

Record the [evaluation manifest](../evaluation.md#freeze-before-testing)
and its digest before sealing the candidate. Check the committed bytes
and validate the chronology, public inventory, split, oracle commitments,
allocations, budgets and cutoffs with `tools.evaluation_manifest.validate`.
If exchanging an optional [signed packet](../milestones/custody.md),
use `signed_plan(external_pin)` with its independently authenticated pin.
Reject any invalid packet.

Only after successful rehearsal, bind the frozen plan and source snapshot
using the SHA-256 of the canonical bytes of `identity(snapshot, manifest)`.
The current inventory adapter covers Linux x86-64 only. Any additional
target needs its own native adapter. Preserve the full payload tree,
including modes, lengths and file hashes. Do not normalize binaries.

`builds(snapshot, manifest, reports)` compares two independently
authenticated build statements with that identity. Each statement has
`candidate`, `platform`, a runner commitment, true `native` and `clean`
flags, and SHA-256 references `inventory`, `walkthrough`, `notices` and
`independence`. Use the field `runner` for the runner commitment. The
inventory must match the exact indented JSON from the build recipe.
Distinct runner and transcript commitments are necessary. The release
owner must also authenticate the actual runners, review their
independence, retrieve and check all referenced evidence and confirm
both installations succeeded. Two directories on one machine cannot
satisfy this condition.

## C02 through C04 arithmetic

Run `python3 -m unittest -v tests.test_trials` for disposable boundary
checks. [The reducers](../../tools/trials.py) take already authenticated
records. They do not read sealed files. The independent custodian must
verify their provenance, bind every raw record to the same candidate
and frozen plan, and run all required tests. Use the exact index by case
ID from the validated plan. Preserve all raw rows and failures even
when a reducer stops. Use no participant names.

* C02 calls `correctness` separately per native target. The 500 rows bind
  the original source, proof and axiom oracle commitments, diagnostic
  and dependency inventories and evidence. For negative cases compare
  the actual reason commitment with the precommitted label. Include
  generated-case totals, the discrepancy count and a directly authored
  Lean pair and mutation record for every required judgment. Check
  actual expressions, claims, all endpoints and every dependency in the
  underlying records. Equal digests alone cannot establish correctness.
* C03 calls `conversions` on the original 100 pairs and 50 library
  entries. Use the least natural level in each declaration, two ordered
  first-attempt mask results, and the original reference-step counts.
  Independently check source recovery, candidate order, absence of model
  calls and the 512-unit, depth-eight setup. `cohort` uses the frozen
  slot order and three adjudicated Boolean rubric items in the order
  assumptions, conclusion and decisive inference. It reports paired
  differences in total points per participant and the sample standard
  error of their mean. Charge unsuccessful writing and editing attempts
  the full time limit. Preserve both the original time and charged time.
  `agents` consumes cumulative trials as arrays of per-submission deltas
  in milliseconds, checks and source tokens, including failed attempts.
  Validate the tokenizer and every submission separately. Use the full
  token budget for unsolved generation tasks in the median comparison.
  Preserve each arm, ID, domain, raw totals and undefined repair rates.
  Keep the first over-budget submission in the record. Refuse further
  submissions after a solution or exhaustion of any budget. The summaries
  separate actual consumption from the amounts charged for failures.
  Retain per-domain and pooled counts for each language and activity,
  including zero conversion categories. Compute threshold medians from
  individual charged records, never from the domain medians.
* C04 calls `platforms` with the authenticated platform set and separate
  ordered observation streams. Independently verify the raw transcript,
  frozen inputs, timing boundaries, accounting and serial comparisons
  first. The [same section C reducer](../../benchmarks/performance.py)
  checks exact counts, unrounded percentiles and peak budgets per target.
  No pooling or sample replacement is allowed.

These arithmetic checks cannot replace the signed study reports, raw
evidence, per-domain reporting or review of every discrepancy.

## C05 and V01 decision packet

Run `python3 -m tools.decision` to list incomplete P0 predecessors without
opening a packet. Add `--final` to include V01. Inventory mode always
reports hold and exits 3. Run `python3 -m unittest -v tests.test_decision`
to exercise the gate mapping, altered inputs and missing approvals.

After qualification use an isolated read-only directory with the
following canonical JSON records. Every pin comes from a trusted channel
separate from that directory. The [signature format](../milestones/custody.md)
uses the approved verifier and Ed25519. No private keys, reader identities
or blind inputs belong in the checkout.

* `roles.json` maps implementers, scorers, auditors and releaseReviewers
  to nonempty arrays of public keys or, for non-signing roles, opaque
  identifiers from the independent role review. Resolve aliases and
  verify actual independence before supplying the roster digest.
* `audit.json` binds the candidate and source, the C01 through C04
  report hashes, one evidence digest for every review topic in
  [the checker](../../tools/decision.py), the findings and their
  reviewed resolutions, and the recommendation. Retain `audit.sig`
  and `audit.trust.json` from the independent reviewer.
* `decision.json` binds the same candidate, source and trial reports,
  the roles and signed audit digests, the P1 scope digest, release
  notes, rollback instructions, all 15 gate records and the release
  review recommendation. Supply `decision.sig` and
  `decision.trust.json`. Use a separate signed index outside the
  immutable payload. No object should include its own digest.
* Each gate must name its exact entry and producer commands, environment,
  runner, UTC interval with microseconds, reviewer and input and output
  digests. Use the [frozen coverage table](coverage.md) for the
  obligations that feed each gate. In either `inputs` or `outputs`
  name each applicable predecessor by task ID exactly once. Use the
  same digest of its report or evidence index in every applicable gate.
  For example, G03, G07 and G11 all reference the same U04 evidence.
  Reserve task IDs for these references. Use descriptive keys for other
  objects. C01 through C04 must match the signed trial index. G14 names
  the signed audit as output `C05`, matching the G12 reference.
  V01 checks the predecessor inventory at G01 and includes the release
  notes and rollback record at G15. Omit any self-reference to V01.
  Store referenced raw objects as regular files in
  `objects/SHA256` with the actual lowercase digest as the filename.

Use the independently established candidate identity and full source
commit. Check the packet before recording the reviewed decision and
repeat with `--final` after marking V01 Done.

```sh
python3 -m tools.decision --packet "$PACKET" --candidate "$CANDIDATE" \
  --source "$SOURCE" --roles-pin "$ROLES_PIN" --audit-pin "$AUDIT_PIN" \
  --decision-pin "$DECISION_PIN"
```

The command checks signatures, identities, roles, references, file
integrity and gate consistency. It cannot establish the truth of signed
findings or replace the producing suites, human review, release archive
or closing ledger procedure. It never modifies the ledger or publishes.

### Shared incremental transcript

In the provisioned A03 tree compile the locked Rust tests before the
public rehearsal. Include both targets with the qualification feature.
Cargo integration tests also build the CLI. Keep the separate target
directory below so that they cannot replace the ordinary release host.
Compilation alone provides no result. Preserve the 900-second deadline
on each test command and inspect every failed run.

```sh
cargo test --locked --offline --release --features qualification --target-dir target/qualification-incremental --no-run --test incremental --lib
python3 tools/qualify.py run A03
```

The edit, project and ticket checks share one execution per suite.
Failure of that execution invalidates all three checks. The independent
integrity group still runs. On timeout the launcher reports available
partial streams, stops the private Cargo process group and waits for
its leader. Keep the worker lifecycle checks for separate Lean groups.
Do not reuse an interrupted transcript or splice another run into it.
