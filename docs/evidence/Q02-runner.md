# Q02 public input and runner check

Source `af96cb38e897b19fea76aa85b091eabd294f67e4`. These are development
observations only. There is no section C result or G09 approval.

The [clean checkout transcript](replays/af96cb38/public-inputs.txt) records
the release-profile preview hash, 22 controls and two live input checks.
The [checksum inventory](replays/af96cb38/SHA256SUMS) covers this transcript
and the [runner probe](replays/af96cb38/runner.json). Reproduce with the
[public control guide](../release/public-performance.md), including
`tests.test_qualification` and `tools.test_roadmap` in the unit test run.
The release profile used the provisioned local Cargo cache. This was not
a clean build study. Other work ran concurrently.

Both edits preserve all 1,000 declaration signatures, change the selected
proof dependency and restore the original linked graph on reversal. The
100-declaration batch passed compilation. A separate 20-declaration sample
from the same generator verified with no unapproved axioms. The test of
the 50-module graph checks linkage and the expected dependency clients.
It supplies no full-project or incremental verification claim.

## Missing prerequisites

`python3 -m benchmarks.performance` exited 3. The local cgroup enforces
17,179,869,184 bytes. Its filesystem is read-only. Five logical CPUs are
visible under a four-CPU quota. This cannot demonstrate the required
dedicated four-core runner, 32 GiB RAM or fresh whole-tree accounting.
The runner operator needs to supply an offline native Linux x86-64 runner
with local SSD, fixed CPU mode, no competing builds and delegated cgroup
v2 memory accounting or an approved equivalent.

Development must still integrate the serial measurement driver, verify
every workload result and compare audited linked edits against clean
verification. The [existing incremental API](../specification/incremental.md)
returns link-only evidence on packages. The reducer and public fixture
alone must never be registered as a passing suite. Start with the probe
and the public checks above. Run `python3 tools/qualify.py run Q02`
only after the complete implementation and registration have been reviewed.
Keep raw samples, all failures and exact workload and environment hashes.
Require all C limits and zero serial mismatches before advancing.

## Additional public checks

These unscored runs used provisioned dependencies, retained caches and
concurrent development processes. Reproduce the live checks and the
collection commands separately with the [driver guide](../release/public-performance.md).
The installed controls use the [Linux executable and manifest pins](../release/linux-build.json).
Each directory includes the recorded runner refusals and raw probes.
Check each inventory with `sha256sum --check SHA256SUMS` in that directory.

| Revision | Development evidence |
| --- | --- |
| `6cd5f42eb0097fc83d2db1648bbd12956458080e` | [Inventory](replays/6cd5f42e/SHA256SUMS), [55 controls](replays/6cd5f42e/resident-units.log), [232 Python tests](replays/6cd5f42e/resident-python.log), [startup](replays/6cd5f42e/startup.log) and [resident verification](replays/6cd5f42e/resident.log) |
| `d2a00685166f676f735f1b7a92375120fb994290` | [Inventory](replays/d2a00685/SHA256SUMS), [60 controls and two live batch checks](replays/d2a00685/batch.log) |
| `9fd1cfb50e3e6c60901e05e2eea5ead5fcb469da` | [Inventory](replays/9fd1cfb5/SHA256SUMS), [44 controls, both lookups and batch replay](replays/9fd1cfb5/lookup.log), [241 Python tests](replays/9fd1cfb5/python.log) |

The CLI and worker agree on the A04 proof identity for `strict_bound`.
The warmup, repeated verification and both alternating proof edits
preserve the same endpoint. All five startup mutations and four stale
worker responses failed. Simulated peak file tests cover the accounting
logic. Native reset behavior and equivalence still need runner review.

The parser and compiler use 100 declarations with input SHA-256
`4b9c5dbc9afb634d344b327badf4c4f82f2423fee33aac504fa35f6d8cfa8b5d`.
The [initial source control](replays/d2a00685/batch-audit-dev.log)
lacked the symmetry judgment. It now requires exactly one equality
premise with the conclusion reversed. The [first independent comparison](replays/d2a00685/batch-audit-dev-2.log)
and [two differences](replays/d2a00685/batch-diffs.log) are retained.
The original hand-written set proof used an explicit element binder.
Mathlib declares the element strict implicit in `Set.Subset`. The natural
proof used `Eq.refl k`, which has different dependencies from `rfl`.
Both variants remain negative controls. The independent reference uses
the intended binders and proof dependencies. The comparison itself
still distinguishes these proofs of the same statement. All 100
declarations agreed after those corrections. Parser and compiler result
digests agree across both Rust clients.

The paired lookup inventory SHA-256 is
`7e6685043a7d75f1b11e1466bbd3760c7d04cb14ed44edf9da4760616eb4b1f7`.
Both implementations passed one warmup and all 100 distinct typed
queries. The local client rejected four bad inputs and five altered
responses. The installed Lean worker's verifier rejected eleven altered
records, including a changed lemma type and a dropped obligation.
Retrieval leaves the holes open and all candidates unverified.

All eight collector entry points refused this host before taking
observations. No medians, percentiles or memory results are asserted.
The remaining work includes both translation directions, full project
verification, incremental checks against fresh serial results and
collection on the approved runner. Maintain all section C limits.

The [complete repository check](replays/d2a00685/check-all.log) at
`d2a00685` ran `make check-all` with provisioned offline dependencies,
one Cargo build job and no Cargo incremental compilation. It passed
237 Python, 12 Lean integration, 11 worker, 199 Rust library, one Rust
binary, nine differential and one Rust to Lean integration test. The
log also contains the pilot and completion runs. These are functional
controls only. The later lookup commit has the separate checks above.
