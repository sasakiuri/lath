# Q03 public Linux rebuilds and distribution hold

This is a development record for Linux x86-64 GNU. No other platform,
candidate sign-off, distribution approval or formal Q03 pass is claimed.
Use the [recipe](../release/rebuilding.md), [input pins](../release/linux-build.json)
and [distribution review](../release/rights.md). All replays below used
public records. No sealed inputs were opened.

## Recipe and earlier observations

At `bd1409cf89ff351591a93d84f6baf00241e1f43d` the locked installer
includes the runtime notices from `bfcce2a`. The [initial records](replays/bd1409cf/SHA256SUMS)
include a successful [repository check](replays/bd1409cf/check-all.log)
with `make check-all`, 39 [focused tests](replays/bd1409cf/units.log) and
a [Q01 replay](replays/bd1409cf/Q01.json) of all five cases with SHA-256
`6e4309106b3901cd11922259900fac5ca33a6703cadea579b4c556ff9887263b`.
Run `python3 tools/qualify.py run Q01` and
`python3 tools/qualify.py run A05` in separate clean, provisioned
worktrees for that revision. Preserve the JSON reports and stderr.
The [A05 replay](replays/bd1409cf/A05.json) passed all eight cases,
including the installed U04 suite of 15 tests. The [verification log](replays/bd1409cf/A05-verify.log)
binds the report to the host digest below. The report SHA-256 is
`74f8906a114d8fe63695d183e6bc58dc5e3e48c7b7c4caa3de28f44cf85ad57f`.
These additional replays leave historical task records intact.

### Failed attempts

* At [bd1409cf](replays/bd1409cf/walkthrough-failed.log), the article
  fixture called a development probe without its base directory. The
  walkthrough failed with an attribute error. The [first inventory](replays/bd1409cf/a.json)
  provides no complete rebuild credit. An installed-only probe now checks
  the linked graph snapshot against the paper snapshot. It also checks
  the distinct v2 input snapshot against the captured files. For this
  article those identities are
  `18821c50d7063bff4a3894c189ca5808c178ed3c5177147bbdb08256e00c783f`
  and `2b26081943a9b52df2025a01fb5715f61b0853e5b93425dbb342b328a5bb7b4f`.
* At `47dda0478398e11999c206093b00fe340b34fead`, the [next walkthrough](replays/47dda047/walkthrough-failed.log)
  stopped at tutorial lint. Exit 3 and `evidence.revoked` indicate loss
  of the attested worker. The [partial attempt](replays/47dda047/SHA256SUMS)
  remains a failure. There was no automatic retry. The later harness
  retains the command trace on failure and tests the failure path.
* A separate diagnostic with the same installed artifact pins used
  `strace --seccomp-bpf -qq -f -s 4096 -e trace=%network,execve,execveat`
  and `-e inject=execve:delay_exit=3s` to delay startup for
  `lath lint Main.lath --json` on the U04 clean manuscript. The
  [response](replays/47dda047/observe-lint-delay.json) had exit 3,
  `evidence.revoked` and a null result. The [control log](replays/47dda047/observe-lint.log)
  records a failed empty-stderr assertion because strace warned about delayed
  wait data. Both [ordinary traced and direct controls](replays/47dda047/observe-controls.log)
  returned 0 on that input. These observations show the failure symptom
  during an intentional stop. The original cause remains unconfirmed.
  Keep the worker liveness check and fail on any recurrence.

## Comparison inputs

Tested source `75a8cfcf0036df8bfce7e6f5334aca5abeb2c1d1`.
The [focused log](replays/75a8cfcf/units.log) covers 50 checks.
The command `python3 -Bu -m tests.rebuild_offline OUTPUT` starts two
separate source, Cargo and installation trees. The [first](replays/75a8cfcf/a.json)
and [second](replays/75a8cfcf/second-path.json) inventories enumerate
735 source files each, 2,039 installed files plus the checksum list
and 414 directories. The serialized records are byte-identical.
Use `cmp a.json second-path.json` in the [record directory](replays/75a8cfcf/SHA256SUMS).
Run `sha256sum --check SHA256SUMS` in each replay directory.

| Item | Raw SHA-256 |
| --- | --- |
| Each complete inventory JSON | `79ebd1fe4f4a7292efdddfd7e0f6042e40764c89d818227cd33b2e3699f0dbe7` |
| Installed bin/lath | `e9c539c74034b668c8aaca4365025e9cd97e5515b95f29e6d5d4a61bf4b7c111` |
| Installed SHA256SUMS | `8fd480689b914189d48dbc0dcb43ecab1a842839254bb9afa38666a25eb95f06` |

No executable contents or notice files were normalized. Times, inode
numbers and ownership are outside the inventory format. The two roots
shared one machine and provisioned toolchain. The comparison cannot
establish independent reproduction on a candidate machine.

## Installed workflows

The [two complete walkthroughs](replays/75a8cfcf/walkthrough.log)
finished successfully. All 31 command and proof lines matched across
the two installations. Each ran ten manuscript examples, the tutorial
and required refusals for an open proof, all eight CI stages, a locked
project, import, export, round trip, successful and stale edit trials,
a diamond build and a paper with citations. Both PDF checks passed.
The trace harness rejected unexpected executables or network activity
on installed command paths. It did not certify a disconnected build
machine. The raw installation inventory was rechecked after use.

## Release hold

The combined Lean library incorporates static GNU MP. The release owner
and rights reviewer must establish the corresponding sources, application
material and instructions for relinking with modified GNU MP, or an
alternative compliant distribution plan, for the exact payload. Resolve
all remaining rights issues and record independent review before G12.
Preserve the native platform, reproduction and offline walkthrough
requirements of G08, G10 and G11. A new candidate needs its own evidence.
Register `python3 tools/qualify.py run Q03` only once the suite covers
the full acceptance criteria and requires the external findings. Until
then, use the recipe above to check new public builds. Keep redistribution
on hold.

## Isolated relinking study

Follow the [relink instructions](../release/rights.md) on the pinned
Linux inputs. These experiments ran outside both installations. The
original worker used the private installation. The other workers used
temporary Lean roots. No library was installed or substituted in Lath.

* At `1a10da51c907df764ddef83f6f3f68bd8e26dfdd` the
  [first replay](replays/1a10da51/study-1a10da51.log) passed 29 focused
  tests and 258 Python tests. The [records](replays/1a10da51/SHA256SUMS)
  include the earlier missing header and incompatible local-exec
  relocation failures. The helper includes the provisioned Clang headers
  and recompiles the affected runtime objects. Compared with the
  development build, the allocator object and both library hashes changed.
* At `9ef89e1ac8b17a7c8b0c9ab1448b2d7c5f88067e` both builds passed the
  worker comparison but [failed reproducibility](replays/9ef89e1a/study-9ef89e1a.log).
  The [two inventories](replays/9ef89e1a/SHA256SUMS) isolate the object
  difference to mimalloc. The bundled Clang 15 expands the current time
  in the allocator banner even with the epoch set.
* At `e9fb365fe426bebf6e852c0afe24d5161eadd3c7` the temporary allocator
  source uses the UTC banner literals for the pinned epoch. Compiling
  with `-Werror=date-time` guards against additional clock macros.
  The [replay](replays/e9fb365f/study-e9fb365f.log) passed 30 focused
  and [259 Python tests](replays/e9fb365f/study-python-e9fb365f.log).
  All nine object hashes and both library hashes matched across fresh
  builds. The [inventory](replays/e9fb365f/SHA256SUMS) includes source
  hashes, the exact commands, dependency lists, requests and replies.

| Compared output | SHA-256 |
| --- | --- |
| Static GNU MP study library | `137162d62bddf8849827986374e6f4fc83b87756c38687f6d1cbf9af7c29b1ef` |
| Dynamic GNU MP study library | `942c83f2641c8962191a2a79d6534fb4d9f411b5f86a29e0d6418afc52485655` |
| Worker replies excluding validated clocks | `8b562bdb6ab15af78a7abcb3d4573f925be1f6dc248ea26f3d5854721ef54ae5` |

The direct workers agreed at trust level zero on the independently
computed [natural number product](replays/e9fb365f/requests.jsonl),
73 closure entries, no axioms and rejection of the product plus one.
All six altered reports failed the controls. This covers one arithmetic
case. It does not establish general equivalence, reproduction of the
installed binary, usability under the installed pins or a right to
redistribute. The release hold and earlier traced failure remain open.

## Worker state at the point of revocation

At `a55d961f4ee73ecb41d60057e13fc337d1dede90` recheck the installed
checksum list, host and tracer against the [recipe lock](../release/linux-build.json).
Use the U04 `CLEAN` bytes from [the command controls](../../tests/qualification_toolchain.py)
as `Main.lath` in a separate empty directory per invocation. Set only
`HOME` to that directory and `PATH` to the private installation's bin
directory in the tracee environment. Use empty stdin. Capture stderr,
stdout, status and calls separately. Run one diagnostic with the delay
below and a separate control without the injection option.

```sh
/usr/bin/strace --seccomp-bpf -qq -f -s 128 -y -o "$CALLS" \
  -e trace=%network,execve,execveat,readlink,readlinkat,read,kill \
  -e inject=execve:delay_exit=6s "$PREFIX/bin/lath" lint Main.lath --json
```

The [record](replays/a55d961f/SHA256SUMS) contains the complete replies
and trace excerpts for exec, the host's child image and stat reads, and
termination. The [check log](replays/a55d961f/diagnosis-checked.log)
records the full trace digests. Both runs selected the same child image
and input snapshot. The [delayed host](replays/a55d961f/delay.trace)
read state `t` (tracing stop) twice for its Lean child before cleanup.
[Worker::live](../../crates/lath/src/worker.rs) requires the expected
executable and state R, S or D for an uncancelled session. The
[response](replays/a55d961f/delay.json) had exit 3, `evidence.revoked`
and no result, byte-identical to the earlier delayed control. Keep the
[tracer warning](replays/a55d961f/delay.stderr) as a failure of the
empty-stderr requirement.

The [ordinary host](replays/a55d961f/plain.trace) read R and S.
The [reply](replays/a55d961f/plain.json) had exit 0, no diagnostics and
matching checked endpoints for `selfEqual`. Lint itself reported
`verified: false`. This identifies a sufficient cause for the injected
failure. There is no worker state trace for the original failure at
47dda047. Its cause remains open. Neither diagnostic replaces a failed
walkthrough. Keep revocation on any unobservable or stopped worker.

## Rebuilding GNU MP from the source archive

Use the [source build procedure](../release/rights.md#rebuild-the-static-archive-from-source)
with the original pinned inputs and the additional Debian m4 archive.
The Debian bookworm amd64 index used for both the headers and m4 had
SHA-256 `9e0b5aabb2465b3d2e7a7fe27f9913846277833f7a2826e7767acccff5b588c5`.
Check InRelease with the Debian archive keyring, match the compressed
Packages index against the signed release and verify the archive
digests before extraction. No system package was installed.

### Differences found during development

With the default GNU MP C flags on GCC 14 the local static archive
had SHA-256 `ea4fe11982ad333950e94fa8caf04ec674ca87491984727ad98106a1ad16fbd7`.
The [comparison](replays/29dae5a9/trial-compare.log) failed. Although
the archive had 629 members and 824 defined external symbols, two
symbols used BSS storage. The supplied archive marks both as common. Preserve the
[configuration](replays/29dae5a9/trial-configure.log.gz),
[build](replays/29dae5a9/trial-compile.log.gz) and
[upstream checks](replays/29dae5a9/trial-check.log.gz). The 190
passing checks do not excuse the inventory difference.

[Isolated recompilation](replays/29dae5a9/trial-common.nm) with
`-fcommon` restored the storage class for `__gmp_junk` in `mp_bpl.o`
and `__gmp_rands` in `rands.o`. The initial symbol reader also
expected identical diagnostics about members without any symbols.
The [ELF section comparison](replays/29dae5a9/trial-members.log)
shows that the supplied `mp_clz_tab.o` and `repl-vsnprintf.o` lack a
symbol table. Their local counterparts have tables without any external
definitions. The reader checks the exact diagnostics separately for
each input and requires both named members on each side. Retain the
GCC pedantic warning about the empty translation unit in
`repl-vsnprintf.c` in the build logs.

### Source and installed controls

The source experiment used `29dae5a968009d03a6bfbd647c8993e4c001c709`
and the original pinned Linux installation. Run
`python3 -m unittest -v tests.test_gmp_rebuild tests.test_relink`
and the documented relink command with `--m4` and an unused output path.

The [replay](replays/29dae5a9/study-29dae5a9.log) passed 41 focused
checks and [279 Python tests](replays/29dae5a9/study-python-29dae5a9.log).
Each fresh build passed the same 190 upstream tests. The
[first](replays/29dae5a9/build-1-study.json) and
[second](replays/29dae5a9/build-2-study.json) reports are byte-identical.
The [inventory](replays/29dae5a9/SHA256SUMS) includes the build and
test logs, tool invocations, input pins, member and symbol records,
test paths, raw requests and all seven sets of replies. The inventories
of defined external symbols match, including the owning archive
member and type of every entry.

| Compared output | SHA-256 |
| --- | --- |
| Source-built GNU MP archive | `dbd0d523b6758ef51b29d827f04ebcf371f6551c7918c620b882267d0dca1893` |
| Generated GNU MP header | `7d87bc6fad61f30b8ab23d5a0075062a9d6ef81eb8cc3916a26fec80dbe903cc` |
| Stored symbol inventory JSON for either archive | `b40427257b7c74d1c82e18864f7685c4784c858ab1314bf2f1b314bdd4c0096d` |
| Lean library with the source-built archive | `bcd2b41e3c22e1d3cc934083457551830cde3778c669e6fd633fd454e4731068` |

The compact canonical symbol map in the study report uses a different
serialization from the indented inventory files. The original static
and dynamic study hashes and the worker digest match the preceding
study. The third library differs from both. It uses the same application
objects, compiled with the pinned development headers. All three
variants checked the public product, rejected the altered goal and
matched the original worker after excluding only validated clocks.
The supplied archive and local build differ in bytes. Independent
confirmation of exact provenance, recipient usability and distribution
rights remains mandatory. Hold redistribution.

## Preserving incomplete walkthroughs

On `c8b06c2391e67dbdde4fa4d63720cd83735e47ba` a
[synthetic network trace](replays/f30bddc3/q03-retention-control.py.txt)
caused the expected rejection despite a zero process exit. Both
[original streams disappeared](replays/f30bddc3/q03-retention-before.log)
when the temporary installation was removed. No network request was made.
An early two-label test [failed](replays/f30bddc3/q03-keep-final-dev.log)
because its expected ordering compared path components instead of serialized
relative names. The test now sorts the actual serialized spellings.

At `f30bddc3dd224f845b48013055a05e85991de784` the
[same control](replays/f30bddc3/q03-retention-after.log) still rejected
the trace and retained both original streams. The recorder captures
each invocation in its own directory before checking exits, trace records,
JSON or proof results. Failed launches, timeouts and partially written
data remain failures. See [the procedure](../release/rebuilding.md).
Run `python3 -m unittest -v tests.test_rebuild` for the controls.
The [records](replays/f30bddc3/SHA256SUMS) cover 37 focused tests
and a clean `make check-all` including 287 Python, 12 Lean integration,
11 worker, 199 Rust library, one binary, nine differential and one
Rust-to-Lean test. The [formal invocation](replays/f30bddc3/q03-verify-f30bddc3.log)
exited 2 for the unregistered suite. No distribution rights, independent
reproduction or historical worker-state finding follows from these tests.

### Complete local walkthrough at f30bddc3

Run `python3 -Bu -m tests.rebuild_offline OUTPUT` on the provisioned
revision above. Both clean builds and both installed workflows
[finished successfully](replays/f30bddc3/walkthrough.log).
The [raw capture archive](replays/f30bddc3/captures.tar.xz) contains
both inventories, installer requests and streams, and 22 installed
invocations per build. Each includes the syscall trace, request,
response, error stream and outcome. Each run checked all ten example
documents and both PDF passes. The expected open-proof and stale
revision refusals occurred in both runs. No diagnostics were suppressed.

The two inventory files are byte-identical. Each records 1,097 tracked
source files and 2,454 installed entries. The installed tree, including
all modes, matches the earlier locked installation at 75a8cfcf.
The [internal manifest](replays/f30bddc3/captures.sha256) lists 277
files. Check the outer inventory first. From the replay directory use
a fresh destination and allow 180 MiB for the uncompressed records.

```sh
sha256sum --check SHA256SUMS
mkdir "$OUTPUT"
tar -xJf captures.tar.xz -C "$OUTPUT"
cmp captures.sha256 "$OUTPUT/SHA256SUMS"
(cd "$OUTPUT" && sha256sum --check SHA256SUMS && cmp a.json second-path.json)
```

| Item | SHA-256 |
| --- | --- |
| Each inventory JSON | `3ea79a34a9a468adda458245ba977c37323a6578648de6b6c092afaf22deaf51` |
| Internal manifest | `b322b16938e604cb9dd0a96556c080718284b1a6950ed368d2900cb21b28f9a3` |
| Retained XZ archive | `cfcf197a4fc4626f402629366e27898087cd259938d211b2f569682642b87dc5` |

The [additional capture check](replays/f30bddc3/capture-audit.log)
records the digest of the intermediate gzip archive. Its decompressed
tar stream matched the retained archive byte for byte. Every final
member was independently checked against the internal manifest.

An attempted comparison against the separate private development
prefix [failed at the checksum file mode](replays/f30bddc3/development-mode-mismatch.log).
All file bytes matched. The development copy used 0700 instead of 0755
on 414 directories and 0600 instead of 0644 on the checksum list.
No permission was normalized. That copy is ineligible as an identical
rebuild. These two successful installs used one machine with offline
dependency resolution. They establish no independent runner identity,
external rights clearance or network isolation of the whole machine.
