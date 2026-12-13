# Public replay on 7cc3c465

The tested source was `7cc3c4651c7b25da73ed7c21fba1be77729bc489` on
Linux x86-64. This replay includes the [deferred premise correction](../../N01-regression.md).
Use the [evidence index](../../README.md) for provisioning and the
[ledger](../../../milestones/tasks.toml) for task decisions. The
[checksums](SHA256SUMS) cover the raw reports and transcripts. Run
`sha256sum --check SHA256SUMS` from this directory to check the archive.

The [policy comparison](policy.txt) uses the blobs on the starting
`master` and tested revision. Every original row retained its priority,
verification command, direct dependencies and full acceptance text.
Five rows gained conditions. The only insertion in the release requirements
was the unified toolchain section. The evaluation thresholds are unchanged.

## Repository checks

In a separate clean worktree with the pinned Lean environment and locked
Rust dependencies available offline, `make check-all` exited 0. The
[log](check-all.txt) includes the reference tests, Lean round trips,
benchmarks, worker checks, Rust formatting, Clippy, locked tests,
differential tests and Lean replay of Rust output. The worktree remained
clean. Timings from concurrent development runs carry no performance claim.

## Public suite replay

The development checkout at the same source revision also had bookkeeping
changes to the ledger and review files during the replay. The runner
checked the pinned policy, sources, inputs and binaries for each suite.
The [tooling tests](tooling.txt) passed 23 cases. The [Lean catalog](catalog.txt)
passed 48 expression checks and 42 method examples. All 73 registered
cases in the following 11 suites passed. Each report was verified against
its recorded SHA-256 on the tested checkout.

```sh
export CARGO_NET_OFFLINE=true
cargo build --locked --offline --release --bin lath-preview --example worker_probe
python3 -m unittest -v tools.test_roadmap tests.test_qualification tests.test_evaluation_manifest tests.test_fixture_intake
python3 -m tests.spec_catalog --lean
```

Run `python3 tools/qualify.py run ID` for each row. Save stdout as
`ID.json` and stderr as `ID.txt` outside the source tree. Check the saved
report with `python3 tools/qualify.py verify ID FILE SHA256` using its
digest. New timestamps and local builds can change the digest.

| Suite | Cases | Report | Transcript |
| --- | ---: | --- | --- |
| N01 | 6 | [JSON](N01.json) | [Search](N01.txt) |
| P01 | 12 | [JSON](P01.json) | [Modules](P01.txt) |
| R02 | 10 | [JSON](R02.json) | [Typed resolution](R02.txt) |
| R01 | 5 | [JSON](R01.json) | [Parser](R01.txt) |
| S02 | 7 | [JSON](S02.json) | [Mathematical IR](S02.txt) |
| S03 | 7 | [JSON](S03.json) | [Scope and substitution](S03.txt) |
| E01 | 6 | [JSON](E01.json) | [Qualification controls](E01.txt) |
| D01 | 8 | [JSON](D01.json) | [Manuscript links](D01.txt) |
| U01 | 6 | [JSON](U01.json) | [Project settings](U01.txt) |
| K01 | 4 | [JSON](K01.json) | [Lean adapter](K01.txt) |
| R03 | 2 | [JSON](R03.json) | [Rust worker client](R03.txt) |

## Independent evidence

Both `python3 tools/qualify.py run S04` and `python3 tools/qualify.py run E02`
exited 2 with empty stdout. See the [S04 error](S04-blocked.txt) and the
[E02 error](E02-blocked.txt). The required trust records were absent.
Follow the [independent fixture procedure](../../../milestones/independent-fixtures.md)
and [evaluation custody procedure](../../../milestones/custody.md) before
retrying. No sealed inputs were opened. This public replay grants no proof,
candidate, platform or release approval.
