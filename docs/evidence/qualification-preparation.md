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
