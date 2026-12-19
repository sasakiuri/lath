# Replaying development evidence

Read the [development acceptance report](development.md) for the tested
revision, ordinary regressions and the separate release decision.

Use the [task ledger](../milestones/tasks.toml) to find each reviewed
source revision, evidence path and outstanding issue. Run
`python3 tools/roadmap.py --json` for the live dependency graph. Evidence
files record observations on a specific checkout. They do not authorize
a release or update task state.

For a recorded suite read its review and follow the commands on that
revision. Provision the exact Git history, Python, Rust and Lean toolchains,
locked dependencies and Mathlib checkout first. The Rust worker and
project filesystem probes require Linux on the development host. Use a
separate clean worktree and build its artifacts locally. A build in a
different absolute directory can change an executable hash.

```sh
export CARGO_NET_OFFLINE=true
make check-all
cargo build --release --locked --offline --example worker_probe
python3 -m unittest -v tools.test_roadmap
python3 -m tests.spec_catalog --lean
```

The reference checks, ordinary unit tests and benchmarks in
`make check-all` are distinct from task qualification. For a public
example, run `python3 tools/qualify.py run R02` after the release-mode
build. Capture stdout and stderr separately. A passing run produces a
new timestamped report with a digest. See the
[report schema](../milestones/qualification.md) before comparing it to
the historical record. Verify saved reports against an independently
trusted digest on their recorded source and binary inputs.

The [baseline](../baseline/8e7b9c5.md) has its own measurement protocol.
The [independent fixture packet](../milestones/independent-fixtures.md)
and [prospective study packet](../milestones/custody.md) are optional
formats with explicit inspection commands. Development and public suites
require neither packet. Keep sealed material outside all development checks.
Q04 must authenticate the study plan and check the split before scoring.
C02 requires independent Lean originals, mutations and review.
Read the [release criteria](../release/v1.0.0.md) for the immutable
candidate, platform, human review and closing requirements.

## Integrated public replay

The [7cc3c465 replay](replays/7cc3c465/README.md) records the clean
repository check, policy comparison, 11 public suites and two missing
external packets after the [search regression](N01-regression.md).
The [checksums](replays/7cc3c465/SHA256SUMS) cover the raw evidence.

The [4cef2416 replay](replays/4cef2416/README.md) covers stricter
independent fixture and study intake checks. See the
[overlap cases](E02-blocked.txt), [layout controls](S04-blocked.txt)
and [checksums](replays/4cef2416/SHA256SUMS).
