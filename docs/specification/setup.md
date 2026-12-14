# Project setup and offline checks

The Linux x86-64 preview uses the [shared package service](project.md) and
the same authenticated Lean installation as the [proof service](service.md).
These commands take local paths only on the command line. No JSON Lines
request can open an arbitrary path or change a lock.

## Commands

| Command | Checks and effects |
| --- | --- |
| `init DIR [--name NAME] [--json]` | Create `lath.toml` and `lath.lock` in an existing directory. The default package name is the directory name. Use an ASCII identifier. Refuse to replace either metadata file. |
| `build DIR [--lock] [--json]` | Resolve and link the local dependency graph. Return ordered module records and SHA-256 digests of their in-memory artifacts. Only the explicit `--lock` option permits a root lock refresh. |
| `doctor [DIR] [--json]` | Check the provisioned tools, platform, pinned imports and a live Lean worker handshake. With a directory, also require that exact project root, its manifest, lock and dependency closure. This operation is read-only. |

For example, from the provisioned checkout, select a new directory name
and use the same binary for each operation.

```sh
mkdir Study
target/release/lath-preview init Study --json
target/release/lath-preview doctor Study --json
target/release/lath-preview build Study --json
```

Running the same initialization again returns `project.exists` and exit 2.
If a pin is missing or stale, a normal build and a project health check
fail without repairing it. Review intentional dependency changes before
using `build Study --lock --json`. The build checks the linked graph in
memory. It grants no proof credit.

## Receipts

With `--json`, all three commands return a [v2 envelope](service.schema.json)
with a null request ID. Success sets `exitCode` to 0, `result.verified`
to false and both diagnostic lists to empty. A failed operation carries
a null result, a stable diagnostic code and an error. An unknown command
returns `invalid_params` and exit 2 without reading stdin.

The `init` and `build` results retain the v1 package fields, including
`order`, `modules`, `artifacts`, `manifestSha256`, `lockSha256`,
`settingsSha256`, `environmentSha256`, `lock` and `proofState`.
The last field is `unchecked`. Initialization also returns `paths` for
the two metadata files. The build snapshot hashes the original canonical
package JSON before adding `snapshot`, initialization paths and the v2
`revision` and `diagnostics` fields. Both `result.revision` and the
envelope snapshot identify that build, including the linked artifacts.
Without `--json` these two commands keep their previous v1 package reply
or the original single `error` object for compatibility.

The doctor command always returns v2. A ready report includes
`state: "ready"`, the platform, the full environment record and its
SHA-256 digest, the worker capabilities in `backend` and an optional
project receipt in `project`. Run it without a directory to check the
installation alone. This mode does not infer a project from the working
directory. Its result revision is the environment digest. The envelope
has null snapshot and revision map with an explicit identity reason.
With a project, the revision and snapshot instead identify the proof
service inputs. The server captures the project again after the live
handshake and rejects a changed receipt.

For all three operations with a project, the envelope revision map
contains the exact manuscript hashes keyed by project-relative file.
If the project has no manuscripts, the envelope uses the hashes of
`lath.toml` and `lath.lock` from the same capture. The embedded package
or project receipt retains its original empty manuscript map. This
permits checking a newly initialized project before writing a theorem.

## Failure controls

A malformed option, an unsafe project or a lock mismatch returns exit 2.
An unavailable installation or revoked worker returns exit 3. The doctor
command validates the executable and its search path, installed libraries,
adapter sources and the full pinned import set before relying on the
worker. It checks the negotiated Lean version, imports, methods, features
and trust level, then rechecks the installation and live process at
release. The installation check does not download packages or invoke
scripts selected by project files.
