# Development acceptance

Revision `2c8c96d6fc6566aa8843f4ecb2ea42c800aae835` passed
`make check-development` on Linux x86-64 in a clean, provisioned
checkout. Cargo used the locked offline dependencies. The source
revision and clean working tree matched before and after the run.

## Scope

The [ledger](../milestones/tasks.toml) assigns development to v0.1
through v0.8 and keeps the release checklist separate. The
[scope comparison](replays/2c8c96d6/dev-review-2c8c96d6.log) against
`fad5c83e3e91b568d5c77b2bce0f3cbf573eccf1` removes the two retired
standalone tasks. It checks that all retained acceptance fields,
verification commands, statuses, weights, priorities and evidence
references are unchanged. U04 and its prerequisites cover all 32
development tasks. All were Done. The [history check](replays/2c8c96d6/dev-history-2c8c96d6.log)
also checks the recorded revisions and report input hashes where
machine-readable reports exist. Manual records are identified separately.

## Regression results

The [full transcript](replays/2c8c96d6/check-development.log.gz)
has uncompressed SHA-256
`c9387252dbb9998187dbe284cf89dac924ee056661f361c92a40ec99cbfc30c7`.

| Check | Result |
| --- | --- |
| Python discovery | 319 passed |
| Lean integration, reasons and semantics | 12 passed |
| Algebra, normalization and completion | 82 applications across 40 lemmas, 32 normalization proofs, both round trips and expansions, isolated draft step |
| Lean worker | 11 passed |
| Rust formatting, Clippy and locked tests | Passed, 199 library tests and one additional test |
| Rust and Python differential tests | 9 passed |
| Rust-generated requests checked by Lean | 1 passed |
| Roadmap controls and development ledger | 6 passed, 32 of 32 development tasks Done |

Before the change the development command was unavailable. The
[uncommitted input check](replays/2c8c96d6/uncommitted-input.log)
rejected a changed test file during editing. On the committed revision
[39 focused checks](replays/2c8c96d6/dev-focused-2c8c96d6.log)
passed. Verify the [archive](replays/2c8c96d6/SHA256SUMS) with
`sha256sum --check SHA256SUMS` inside its directory.

## Separate release decision

The [release inventory](replays/2c8c96d6/dev-release-2c8c96d6.json)
reported hold with exit 3. The [summary](replays/2c8c96d6/dev-summary-2c8c96d6.json)
shows three of ten release-only tasks Done. Q04, C01 through C05
and V01 remain outstanding. All fifteen gate decisions, ten vetoes,
evaluation cutoffs and the closing sequence remain in force.

[Interrupted public checks](replays/2c8c96d6/release-scope-stops.log)
received no credit. The [earlier sequence](replays/5319adcf/SHA256SUMS)
retains the original failures and partial T03, U04, A04 and A05 logs.
The [separate U03 control](replays/914a25b6/SHA256SUMS) retained matching
binary inventories on both sides of the interruption. It produced no
successful report. These records do not establish a public rehearsal,
independent review, permission to distribute or approval to publish.
