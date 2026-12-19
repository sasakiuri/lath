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

During a rehearsal save `tools.qualify.encode(tools.candidate.snapshot(prefix))`
before the public commands. Keep the bytes with the transcript. Call
`readonly(before, after)` on the snapshots around each read-only workflow.
Include each project's working sources, configuration and lockfiles in
the per-workflow comparisons even when outside the checkout. Capture all
commands, exits, logs and findings. Run `make check-all`, every standalone
check and every reviewed public suite. Never execute strings from task
data. Use `verify_matrix(snapshot, reports, pins)` with raw report bytes
and separately trusted SHA-256 values indexed by registered prerequisite.
It checks registered reports against the live provisioned checkout.
Missing registrations fail. Standalone transcripts, installed command
coverage, input comparisons and zero unresolved correctness defects still
need separate review.

Use `signed_plan(external_pin)` for the existing [public commitment
format](../milestones/custody.md). The pin comes from an independently
authenticated channel. This path checks the signature, approved verifier,
chronology, published inventory, split, oracle commitments, quotas,
assignment and thresholds without resolving any private identifier.
No blind inputs or independently authored answers belong in development.

## C01 comparison

Only after successful rehearsal, bind the signed plan and source snapshot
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
and signed plan, and run all required tests. Use the exact index by case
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
  calls and the 512-unit, depth-eight setup. `cohort` uses the signed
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
* C04 calls `platforms` with the authenticated platform set and separate
  ordered observation streams. Independently verify the raw transcript,
  frozen inputs, timing boundaries, accounting and serial comparisons
  first. The [same section C reducer](../../benchmarks/performance.py)
  checks exact counts, unrounded percentiles and peak budgets per target.
  No pooling or sample replacement is allowed.

These arithmetic checks cannot replace the signed study reports, raw
evidence, per-domain reporting or review of every discrepancy.
