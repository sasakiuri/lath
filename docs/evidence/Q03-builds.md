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
