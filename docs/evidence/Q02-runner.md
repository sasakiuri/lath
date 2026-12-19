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

## Conversion and project controls

These two clean revisions add three public workload drivers. All eleven
drivers exercised so far refused the local machine before collection.
No percentile, memory compliance, full project verdict or G09 result
follows. The [reproduction guide](../release/public-performance.md)
distinguishes live development commands from collection on the runner.

* `5011cbd1a8d1dc8e1408849168e993bc9c290a8c` passed
  [47 focused tests, both live conversions](replays/5011cbd1/translation.log)
  and [244 Python tests](replays/5011cbd1/python.log).
  The disposable client built from the recorded tree has SHA-256
  `97ef75ee37735dc71ed16f0ed9bb624569739077e13c7e85d5a4ca5765c53de1`.
  Both warmup and replay matched the [direct Lean original](replays/5011cbd1/original.request)
  through both endpoints. Each direction rejected stale IDs, seven
  mutations and the wrong original. The [inventory](replays/5011cbd1/SHA256SUMS)
  includes both probes and gzip-compressed, unscored transcripts. The
  transcript hashes in the log are for their decompressed contents.
* `48a90465a4dbc8fc0dd1cb11e759b578bd2da396` passed
  [52 focused tests and the live controls](replays/48a90465/project.log)
  and [249 Python tests](replays/48a90465/python.log). The installed CLI
  verified 40 claims in two modules, including a cross-module citation.
  All declarations matched the independently checked proof families.
  The stage summary SHA-256 was
  `b55389dff43214173819c48f176c19e3837fe8b02161d89459f4a473f0f3ecd5`.
  The log records the digest of the large CLI response. Eight altered
  project proofs were rejected. Both startup checks still agreed.
  For the full input, only the 50-module graph and all 1,000 independent
  Lean originals were checked. The [inventory](replays/48a90465/SHA256SUMS)
  includes the ten reference batches, the smaller control and probe.
  The build result remains unchecked. A complete installed cold series
  and both incremental series with fresh serial comparisons remain open.

### Rejected development attempts

The [original Lean input](replays/48a90465/rejected-binder.lean)
produced [unused binder diagnostics](replays/48a90465/rejected-binder.json)
and [failed](replays/48a90465/project-originals.log). Naming that unused
strict implicit argument `_z` preserves the binder kind. The checker
continues to require zero diagnostics. The [first projection comparison](replays/48a90465/project-validate.log)
omitted the terminating newline in the expected range. The independent
specification parser gives source range `[0,72)` and projected range
`[0,79)`. Both spans are now tested. The
[corrected comparison](replays/48a90465/project-validate-2.log) and
[streaming comparison](replays/48a90465/project-stream.log) agree.
The [rehearsal at fe79c9d9](replays/48a90465/project-replay-fe79c9d9.log)
stopped on a misspelled import before original checking. The corrected
revision loads the reference function when the module is imported and
tests a rejected original. No failed attempt contributes a sample.

## Linked edits and complete collection order

At `c8e617a289f9db538029d28399dc94157c3aa7b0`, run
`python3 -m tests.performance_linked "$PREFIX" "$LINKED_CONTROLS"`
in the clean provisioned tree with a new output directory. The
[replay](replays/c8e617a2/linked-replay-c8e617a2.log) passed 44 focused
checks, the disposable client's seven incremental tests, formatting,
Clippy and the live comparisons. The client SHA-256 was
`d3723aa808bc2422e96d2aabf4b435b107c5102d4fbb9988e58995d302997953`.
The separate [make check-all log](replays/c8e617a2/linked-suite-c8e617a2.log)
includes 255 Python, 12 Lean, 11 worker, 199 Rust library, one binary,
nine differential and one Rust-to-Lean test.

In the four-module control the initial state, a leaf edit to M3 and a
subsequent edit to M1 each matched a new serial process and independent
Lean originals. The last edit invalidated M1 and M2. Reuse required
the same claim bytes. New proofs required ordered kernel requests.
The comparison preserves the raw IDs and clocks and checks them before
excluding those fields from semantic equality. The [inventory](replays/c8e617a2/SHA256SUMS)
includes six compressed transcripts, all three pairs of originals and
replies, the lock and both error records. Changing the first conclusion
to `n = 0` failed with [proof.reflexivity](replays/c8e617a2/resident.stderr).
Appending a space to the lock failed with
[package.lock_mismatch](replays/c8e617a2/stale.stderr).
Neither attempt emitted any partial result.

### Development failures

The [initial compile](replays/c8e617a2/incr-project-compile.log) caught a
claim representation mismatch. Two proposed changes to the host produced
[different](replays/c8e617a2/incr-dry-host.log)
[digests](replays/c8e617a2/incr-dev-host.log). The [restored build](replays/c8e617a2/incr-restored-host.log)
matches the installed pin. Only a hash-checked disposable copy receives
the development accessors. The [first prototype](replays/c8e617a2/linked-prototype.log)
used a parent component in the project path. The [next](replays/c8e617a2/linked-prototype2.log)
expected CLI envelope fields in the internal package. Use canonical paths
and validate the native snapshot directly. Keep the CLI checks intact.

### Unqualified machine

At `b8e543a702300e2f5be1ce99f9d67e75aac49c1b`, the
[supervisor controls](replays/b8e543a7/series-verify-b8e543a7.log)
passed 64 focused tests and [265 Python tests](replays/b8e543a7/series-python-b8e543a7.log).
The [host probe](replays/b8e543a7/series-host-b8e543a7.json) exited 3.
It reported five logical CPUs, a quota of four, a 16 GiB limit and a
read-only cgroup mount. All thirteen individual drivers and the
[combined run](replays/b8e543a7/series-refusal.log) stopped before
measurement. The [inventory](replays/b8e543a7/SHA256SUMS) includes
each probe. Synthetic records exercise ordering and tamper detection.
They supply no timing, memory or equivalence result for section C.

Follow the [public procedure](../release/public-performance.md#complete-public-sequence)
after runner and accounting review. The complete installed 1,000-claim
build, 20 cold project observations and each series of 100 edits with
fresh serial comparisons are outstanding. Retain all 1,080 observations,
1,110 timing values, original transcripts and failures. Preserve every
budget. The formal Q02 suite and G09 remain open.

## Controller checks before dispatch

At `84ff14f23535dff8dce47b7668aa2fa35a2b3004` a synthetic supervisor
below a 16 GiB domain under a 32 GiB mount point
[escaped detection](replays/2ffee120/hierarchy-baseline.log). No
measurements used that hierarchy. At
`2ffee120afafea1684d96d3620d74599d2c995f1` the [replay](replays/2ffee120/series-verify-2ffee120.log)
passed 69 focused controls and [270 Python tests](replays/2ffee120/series-python-2ffee120.log).
A nested three-core limit stopped the supervisor and all individual
drivers. Both the supervisor's domain and the target subtree are
checked, including shared ancestors, effective CPU sets and applicable
controller limits. The [inventory](replays/2ffee120/SHA256SUMS)
includes the separate supervisor and delegation probes.

At `f2b54ad6805f9048a4f8bdff043d33507d219d92` the
[replay](replays/f2b54ad6/series-verify-f2b54ad6.log) passed 74 focused
checks and [275 Python tests](replays/f2b54ad6/series-python-f2b54ad6.log).
The live helper created a descendant that touched a 64 MiB region,
unmapped it and touched a new 8 MiB region. Tests used ordinary files
with synthetic readings for the controller interface. They rejected
missing charges, a cumulative second peak, an inconsistent lifetime
peak and changed process membership. A failed control prevented dispatch.

In a clean checkout run the following with separate fresh output paths.
The deliberately invalid delegation here is the read-only mount root.

```sh
python3 -m unittest -v tests.test_controller_paths tests.test_accounting tests.test_section_c
python3 -m benchmarks.performance
python3 -m benchmarks.performance /sys/fs/cgroup
python3 -m benchmarks.accounting /sys/fs/cgroup "$CONTROL_OUTPUT"
python3 -m benchmarks.section_c "$PREFIX" /sys/fs/cgroup "$PUBLIC_RUN"
```

Both [supervisor](replays/f2b54ad6/supervisor-f2b54ad6.json) and
[delegation](replays/f2b54ad6/series-host-f2b54ad6.json) probes exited 3.
The standalone control, combined supervisor and each individual
collector refused the environment. The [inventory](replays/f2b54ad6/SHA256SUMS)
contains their observations. No measurement leaf was created.
Use the [private delegation procedure](../release/public-performance.md#check-peak-accounting-before-collection)
on the reference machine. The operator must review the kernel, namespace
limits and independent peak accounting there. This local control cannot
replace that review or any section C observation.

The clean [make check-all replay](replays/f2b54ad6/accounting-suite-f2b54ad6.log)
at the same revision passed 275 Python tests, 12 Lean integration
tests, 11 worker tests, 199 Rust library tests, one binary test,
nine differential tests and the Rust-to-Lean definition comparison.
The pilot, normalization and completion checks also passed. These
results provide no performance qualification.

## Control records at the end of a series

On the previous supervisor a synthetic change to `warm/lifetime.json`
during the last workload [escaped the final comparison](replays/42745935/retention-baseline.log).
The earlier digest comparison covered the main responses and sampled
logs but omitted some auxiliary records. No public series was scored.

At `42745935287a24824b51ddd2c9f2fce50c46ec1a` the supervisor records
the complete expected file set and supporting hashes for each workload,
including retained error streams for fresh comparisons, lock results,
independent originals, startup packets, compiler identities, inputs,
exit and lifetime records. The aggregate comparison requires an exact
file inventory and rejects aliases. It verifies the progress log against
the sequence actually written and checks the separate serial peak for
each edit and warmup.

The [83 focused controls](replays/42745935/series-verify-42745935.log)
and [280 Python tests](replays/42745935/series-python-42745935.log)
passed. Run `python3 -m unittest -v tests.test_section_c` to exercise
missing and changed files, duplicate links, a missing or excessive
serial peak, reordered observations and a complete synthetic sequence.
The [records](replays/42745935/SHA256SUMS) also cover both probes, the
accounting refusal and every driver. The hardware and independent
accounting requirements remain open.

The separate [make check-all run](replays/42745935/accounting-suite-42745935.log)
on the clean revision passed 280 Python tests, 12 Lean integration tests,
11 worker tests, 199 Rust library tests, one binary test, nine differential
tests and one Rust-to-Lean comparison. The pilot and completion checks
passed. The [Q01 run](replays/42745935/Q01.log) covered the 44 P0
requirements, 15 gates, six P1 decisions and 45 frozen files, then
exercised the installed examples and the protocol. The [report](replays/42745935/Q01.json)
has SHA-256 `6678e0dfabcdb95a19e783067f555d3fe4c09bee6cab5eaf24a161a8c94ec14b`.
Run `python3 tools/qualify.py run Q01` on the provisioned revision.
The [stored report check](replays/42745935/Q01-verify.log) used
`python3 tools/qualify.py verify Q01 REPORT TRUSTED_SHA256` with the
digest above. This is a development replay of Q01 only.

## Untimed memory windows

On `f30bddc3dd224f845b48013055a05e85991de784` the
[synthetic control](replays/4660ae0d/q02-peak-control.py.txt)
found that all ten warmups and the separate semantic capability
exchange could [exceed the reported lifetime maximum by one byte](replays/4660ae0d/q02-peak-before.log)
without failing the aggregate check. This exercised the supervisor
only. No cgroup measurement or score was involved.

At `4660ae0d5d4c8221cc668e5945f47ad5c2f996ac` both the individual
resident driver and the supervisor check every recorded window
against the process-tree lifetime peak. Require positive integer
byte counts, anonymous, file and kernel counters, exact window counts,
and agreement with every timed observation. Startup windows remain
outside the percentile denominators. Run
`python3 -m unittest -v tests.test_resident tests.test_section_c`.
All [eleven excesses](replays/4660ae0d/q02-peak-after.log) were
rejected. The [replay inventory](replays/4660ae0d/SHA256SUMS) covers
65 focused controls and 288 Python tests. The
[probe](replays/4660ae0d/q02-host-4660ae0d.json) exited 3.
[Formal Q02](replays/4660ae0d/q02-verify-4660ae0d.log) exited 2
because the suite is unregistered. The runner, accounting review,
full measurements and serial comparisons remain outstanding.
