# Public intake and search replay on 4cef2416

Tested `4cef2416e2c9f44e6345407d3a9fd43810e4cb60` on Linux x86-64
after tightening the [fixture](../../../milestones/independent-fixtures.md)
and [evaluation](../../../milestones/custody.md) checks. Use the [ledger](../../../milestones/tasks.toml)
for task state. Run `sha256sum --check SHA256SUMS` here to check the
[archived reports](SHA256SUMS).

## Reproduction

With the pinned toolchains, provisioned Mathlib and offline crates on the
tested source, run these checks from the repository root.

```sh
export CARGO_NET_OFFLINE=true
python3 -m unittest -v tests.test_evaluation_manifest tests.test_fixture_intake tests.test_qualification tools.test_roadmap
make test
python3 -m tests.spec_catalog --lean
cargo build --locked --offline --release --bin lath-preview --example worker_probe
```

The [focused run](tooling.txt) passed 25 tests. The [unit run](unit.txt)
passed 202, including the two new regression tests. The [Lean catalog](catalog.txt)
checked 48 expressions and 42 method examples. Before the implementation
commit the runner correctly refused the modified `tools/qualify.py` as an
uncommitted input. No stale result was reused.

Run `python3 tools/qualify.py run ID` and save stdout and stderr separately
for each suite below. Each JSON report has the suite ID as its filename
stem. The adjacent text file records the case results and report hash.
All 73 cases passed. Each report passed `python3 tools/qualify.py verify ID FILE SHA256`
at the tested revision. Replays produce new timestamps.

| Scope | Reports |
| --- | --- |
| Evidence and Lean | [E01](E01.json), [K01](K01.json), [R03](R03.json) |
| Manuscripts and typed scopes | [S02](S02.json), [S03](S03.json), [D01](D01.json) |
| Rust and project services | [R01](R01.json), [R02](R02.json), [P01](P01.json), [U01](U01.json) |
| Typed retrieval | [N01](N01.json) |

The [earlier complete repository check](../7cc3c465/README.md) applies to
its own revision. The compiler, worker and language specification have
unchanged Git blobs since that check. This replay exercises the changed
qualification code and tests. It does not certify a release candidate.

## Scope of the controls

The [E02 findings](../../E02-blocked.txt) preserve the overlap and time
counterexamples. The ordered 50 N01 manuscripts have the same SHA-256
before and after moving their definitions into the shared public fixture
module. The [S04 findings](../../S04-blocked.txt) preserve four changes
that left the grammar tree unchanged. Real mathematical differences,
equivalent tasks and study provenance still require independent review.

The commands `python3 tools/qualify.py run S04` and
`python3 tools/qualify.py run E02` both returned exit 2 with empty stdout.
See the [S04](S04-blocked.txt) and [E02](E02-blocked.txt) diagnostics.
No independent packet was available. No sealed input was examined.
