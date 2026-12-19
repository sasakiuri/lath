# Public qualification preparation

These development replays cover public input inventories, arithmetic
and rejection controls. They give no release credit. The
[ledger](../milestones/tasks.toml) remains authoritative. Use the
[preparation procedure](../release/candidate-checks.md) and run
`sha256sum --check SHA256SUMS` inside each linked replay directory.
No sealed input, study response, reviewer signature or candidate
approval was supplied or inferred.

## Q04 and C01

At `f57a5bd1e72c3d02d898360621718954465cbcc2`, run
`python3 -m tools.candidate "$PREFIX"` on the public Linux install.
The [inventory](replays/f57a5bd1/candidate-f57a5bd1.json) covered
1,100 tracked files and 2,454 installed entries. The two input
snapshots agreed. The command exited 3. Of 37 Q04 prerequisites,
31 had registered suites, four had standalone commands, and Q02 and Q03
had no registered suite. The [records](replays/f57a5bd1/SHA256SUMS)
include 32 focused checks and 292 Python tests. Identity controls
reject changed sources, dependencies, support sets and payloads, reused
runners or transcripts and a changed raw inventory. A signed plan,
complete public rehearsal and independent native installations remain
required. No candidate was sealed.

## C02, C03 and C04

At `c83ca91b671007a01de7c9f10d869ef2adbea38c`, run
`python3 -m unittest -v tests.test_trials`. The
[records](replays/c83ca91b/SHA256SUMS) cover 50 focused checks and
297 Python tests. Disposable inputs exercised A denominators,
mutations and faults, fresh and library conversion thresholds,
masked completion, anonymous assignment order, time and token charges,
undefined spontaneous repair rates and separate platform budgets.
These are arithmetic tests only. Independent direct Lean judgments,
actual study participation, raw scored outcomes and approved native
measurements remain mandatory.

## C05 and V01

At `5319adcf2d9448d12ab2716b6961f4559254f3d3`, run
`python3 -m unittest -v tests.test_decision tests.test_trials tests.test_candidate`.
The [inventory](replays/5319adcf/SHA256SUMS) includes 43 focused checks,
303 Python tests and the 13 standalone S01 controls. The gate map
matches the 15 required evidence names and producer lists in
[the release policy](../release/v1.0.0.md). Controls reject an
implementer or scorer in the approval roles, incomplete audits,
missing gates, changed commands or candidate identities, unknown
verdicts and unaddressed issues.

Both `python3 -m tools.decision` and `python3 -m tools.decision --final`
exited 3 with a hold. The [predecessor check](replays/5319adcf/predecessor-hold-5319adcf.json)
and [final check](replays/5319adcf/decision-hold-5319adcf.json) differ
by V01 itself. Each explicit `python3 tools/qualify.py run ID` for
Q04, C01, C02, C03, C04, C05 and V01 exited 2 for an unregistered
suite. These refusals are retained separately. No signature check on
an actual candidate, complete gate assessment or release decision
has taken place.

## Public development replay at 5319adcf

Use the full C05 and V01 preparation revision above for these results.
[The public input snapshot](replays/5319adcf/public-inputs.json)
has SHA-256 `af56f3951d98188322aca69a59a41e8b250e338cfbb6f365a4db41f76d59c3ca`.
It lists the actual inventory from the private development installation.
Its directory and checksum-file modes differ from those of the locked
builds. Do not use it as a candidate payload. The Rust preview and
[probe hashes](replays/5319adcf/matrix-build-5319adcf.log) are distinct
from the installed distribution host. Run the following on the
provisioned source revision with an offline Cargo cache.

```sh
cargo build --locked --offline --release --bin lath-preview \
  --example completion_probe --example derive_probe --example explicit_probe \
  --example worker_probe --example paper_probe --example project_conversion_probe
make distribution
```

The separate [make check-all](replays/5319adcf/decision-make-all-5319adcf.log)
covered B01, 303 Python tests, 12 Lean integrations, 11 worker tests,
199 Rust library tests, one binary test, nine differential tests and
one Rust-to-Lean check. B02 used the pilot and completion commands in
that run plus [vocabulary](replays/5319adcf/standalone-B02-5319adcf.json).
B03 ran the [architecture](replays/5319adcf/standalone-B03-architecture-5319adcf.json)
and [worker](replays/5319adcf/standalone-B03-worker-5319adcf.json) controls
with three repeats each and [syntax](replays/5319adcf/standalone-B03-syntax-5319adcf.json)
with seven. Other development checks shared the host. No section C
timing or memory claim follows from these raw records.

For the registered public checks run `python3 tools/qualify.py run ID`
and retain stdout, stderr, status and report digest separately.
Recheck each successful report with
`python3 tools/qualify.py verify ID REPORT TRUSTED_SHA256` on the same
provisioned revision. Each local verification used the captured digest
to check consistency. No external authentication is implied.
The [inventory](replays/5319adcf/SHA256SUMS) includes the following
first 12 completed replays and their verification logs.

| Suites | Passed cases |
| --- | ---: |
| E01, S02, S03, D01 | 28 |
| K01, K02 | 8 |
| R01, R02, R03 | 17 |
| N01, U01, P01 | 24 |

These 77 cases do not constitute the entire public matrix.

### Additional control results and interrupted Q01

The same source passed T01 (3), K03 (4), D02 (7) and P02 (14).
[Q01 failed](replays/5319adcf/Q01.log) with
[exit 2 and no report](replays/5319adcf/Q01-result.json). Its
coverage, P1, inventory and reference checks succeeded. The installed
walkthrough raised `ENOSPC` while copying the Lean distribution.
The operator scheduled the suite while the separate two-build Q03
walkthrough was using the same temporary filesystem. A
[capacity observation](replays/5319adcf/overlap-5319adcf.json)
after cleanup of the failed copy, while Q03 was still running, showed
624,361,472 bytes available for a tree containing 1,497,188,910 file
bytes before allocation overhead. This observation postdates the
failure. It is not an instantaneous measurement at the failed syscall.

The public sequence at this revision cannot pass. Preserve the failure.
It gives no new Q01 or Q04 credit and does not demonstrate a change
to any previously checked mathematical claim or frozen contract.
The historical Q01 report concerns its original revision only. Run
installation workflows serially in fresh roots with checked temporary
capacity. Keep any later development replay distinct. No release
candidate or sealed study was involved.

### Separate installation capacity control

At `4156aca816dff9ef24b1c95f557185017b6dae1d` the two-build command
and the public installation wrapper share a nonblocking advisory lock
on the temporary root for this user. Before running an installation
suite, compare the destination capacity and available inodes against
the size of the reference tree with per-file allocation rounding.
Recheck source and payload snapshots after execution. This blocks
known shortages and overlapping guarded installations. It cannot
reserve space against unrelated writers or estimate every temporary
allocation. Keep other installation commands out of the run.

An early [unit test](replays/4156aca8/capacity-dev.log) failed on an
incorrect test attribute before exercising contention. Using the
fixture's source commit fixed the control. The
[records](replays/4156aca8/SHA256SUMS) include 47 focused checks and
306 Python tests. Use `python3 -m unittest -v tests.test_candidate tests.test_rebuild`.
With the previous two-build run finished, use the following commands on the later revision.

```sh
python3 -m tools.candidate "$PREFIX" --walkthrough Q01 > "$REPORT"
python3 tools/qualify.py verify Q01 "$REPORT" "$TRUSTED_SHA256"
```

The [separate Q01 control](replays/4156aca8/capacity-Q01-4156aca8.log)
found 2,606,338,048 bytes available against an estimate of 1,503,137,792.
All five tests passed. The [report](replays/4156aca8/capacity-Q01-4156aca8.json)
has SHA-256 `96c5a28134285a3eda0658361057bca10f1407c026f47231e84421a62b91d2f4`.
The [consistency check](replays/4156aca8/capacity-verify-4156aca8.log)
accepted those bytes. The interrupted Q01 on 5319adcf remains a failure.
Do not combine these two revisions for rehearsal or candidate credit.

### Incremental timeout and changed U03 host

R04 (3), N02 (7), N03 (7) and U02 (9) passed on 5319adcf, bringing
the subtotal to 20 suites and 131 cases. Retain the following failures
alongside the Q01 installation error.

* [A03](replays/5319adcf/A03.log) reached the 900-second limit on the
  integration command for the edit stream. The library tests and the
  later project and ticket tests passed. The original cache saved
  successes only, so the later checks could start another integration
  command. They cannot rescue the original [exit 2](replays/5319adcf/A03-result.json).
* [U03](replays/5319adcf/U03.log) finished nine unit tests, then rejected
  a stale manifest with [exit 2](replays/5319adcf/U03-result.json).
  The initial build and [U02](replays/5319adcf/U02.json) bound the
  ordinary release host to
  `0302ea4bee0955a55dc9e1bfe5319c843806db2c9b78d8ee1506921e526ceb6c`.
  The [later inspection](replays/5319adcf/host-observation.json)
  found the release path linked to the Cargo binary with feature
  `qualification`, SHA-256
  `c18f809ed7a66acdf69b3b2877b447943cf99332089471b8a298cfbf86227295`.
  Its modification time falls inside both U03 and A03. The A03 integration
  command built that feature in the shared release target directory.
  The runner did not retain a full initial U03 manifest. The tracked
  source and installed payload comparison alone cannot detect this
  local executable change. Keep any later reports using different hosts
  separate. A partial report or a successful unit test cannot count.

### Separate incremental control

Revision `05914fff424a44a101f3c10b8f22c1c01f228b90` ran in a separate
checkout. The [synthetic timeout](replays/05914fff/incremental-shared.py.txt)
recorded [three starts before](replays/05914fff/timeout-control-before.log)
and [one after](replays/05914fff/timeout-control-after.log). Both
suites failed as required. The [records](replays/05914fff/SHA256SUMS)
include 32 focused tests and 310 Python tests. A real subprocess
control checks the timeout, partial output and process group cleanup.
The following commands used the existing 900-second limits for each
test invocation. Only compilation ran in advance.

```sh
cargo test --locked --offline --release --features qualification --no-run --test incremental --lib
python3 tools/qualify.py run A03
python3 tools/qualify.py verify A03 "$REPORT" "$TRUSTED_SHA256"
```

All [four checks](replays/05914fff/incremental-A03-05914fff.log)
passed. The 1,000 edits yielded 250 verified, 250 incomplete, 450
rejected and 50 unavailable results, with 150 reuses. The transcript
digest was `f4e31fcf2f4167beacef9ca0e377b898f47c14b13c927fae065a70f1accbff25`.
The [report](replays/05914fff/incremental-A03-05914fff.json) passed
[consistency verification](replays/05914fff/incremental-verify-05914fff.log)
with SHA-256 `298eb2a30937ad5a410f820b46f0f8b850f59764896db1867e8b84d74d00010f`.
This control does not repair the earlier sequence or establish Q04.

### Pinned binaries for public suites

On 5319adcf, [T02](replays/5319adcf/T02.json) passed five cases
with a [validated report](replays/5319adcf/T02-verify.log). The
subtotal is 21 suites and 136 cases. The three failures remain.

At `914a25b69bcab70cbea94a125d704a307b2577c4` the
[command control](replays/914a25b6/isolation-control.py.txt)
captured Cargo arguments without launching a trial. It showed the
[shared target](replays/914a25b6/isolation-control-before.log)
and then [separate targets](replays/914a25b6/isolation-control-after.log)
for the public host and incremental tests. The new inventory hashes
all registered public binaries before execution, checks every
report against those hashes and rechecks the live binaries. Run
`python3 -m unittest -v tests.test_incremental_runner tests.test_candidate`.
The [records](replays/914a25b6/SHA256SUMS) include 40 focused tests
and 313 Python tests. Controls reject an aliased build directory,
a changed host, an inconsistent report and a late substitution.
These unit checks make no claim about a complete public rehearsal.

### Public arithmetic for C03

At `2c4ae23fba50da410b832d93e39a5e3c15676262` run
`python3 -m unittest -v tests.test_trials`. On the
[disposable control](replays/2c4ae23f/domain-control.py.txt) the
[earlier reducer](replays/2c4ae23f/domain-control-before.log)
omitted the actual elapsed time of an unsuccessful editing exercise
and allowed a further submission after all five checks were used.
The [new reducer](replays/2c4ae23f/domain-control-after.log) retains
90 ms alongside the 900,000 ms charge in that control and rejects
the extra submission. It reports each language's raw and charged
costs with pooled and per-domain counts. Conversion counts retain
zero categories. Undefined repair rates remain undefined.
The [records](replays/2c4ae23f/SHA256SUMS) include 40 focused tests
and 314 Python tests. These are arithmetic boundary checks. No
participant outcomes or scored agent attempts were collected.

### V01 evidence coverage

Revision `c9a7b38a112baa0a269533e510dc6600aba50b13` checks the
[Q01 map](../release/coverage.md) against its frozen hash. The 44
mandatory tasks have 106 entries across the 15 gates. Require named
evidence for the 104 predecessor entries and a consistent digest
where one task feeds multiple gates. V01's own two entries concern
G01 predecessor closure and G15 decision materials. Neither requires
the hash of the enclosing decision.

An [unbacked metadata control](replays/c9a7b38a/coverage-control.py.txt)
provided only unnamed hashes. The [previous structural check](replays/c9a7b38a/coverage-control-before.log)
accepted those placeholders without identifying any task. The
[revised check](replays/c9a7b38a/coverage-control-after.log) rejects
them at G01. Neither control included a signed packet or an approval.
Run `python3 -m unittest -v tests.test_decision`. The
[records](replays/c9a7b38a/SHA256SUMS) include 39 focused checks
and 315 Python tests. The controls remove named U01 through U04 and
P02 inputs, substitute one of several U04 references and change the
pinned coverage map. All these changes are rejected.

Both `python3 -m tools.decision` and `python3 -m tools.decision --final`
reported hold and exited 3. The [first inventory](replays/c9a7b38a/coverage-preliminary-c9a7b38a.json)
has eight unfinished predecessors. The [closing inventory](replays/c9a7b38a/coverage-final-c9a7b38a.json)
also includes V01. No gate received credit.
