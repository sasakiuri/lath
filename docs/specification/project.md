# Project settings and locks v1

This target contract covers U01 and P02. See the [command contract](toolchain.md)
for effects. The preview compiler still uses the development environment.

## Discovery and defaults

Resolve a file relative to its containing directory. Walk up to the nearest
`lath.toml`. For an explicit project root require the manifest at that root
and reject targets outside it or across nested project boundaries. An unreadable,
malformed or unsupported manifest is a configuration error, even if a valid
parent exists. A sibling `lath.lock` without a manifest is also an error.
At each directory up to and including the selected root, require the exact
lowercase names `lath.toml` and `lath.lock` for any metadata present.
Reject ASCII case variants even when the canonical names are absent or
there is a valid manifest above them. The Linux preview uses a
case-sensitive filesystem. It checks at most 256 directory entries per
level. In larger or search-only directories it probes the 510 alternative
spellings using metadata alone. Never follow links or open unrelated files
for this check.

Reject symlinks on project paths, absolute manifest paths, drive or network
prefixes,
backslashes, empty components, `.` and `..`. Resolve paths relative to the
manifest, never the caller's current directory. Recheck containment under the
filesystem write protocol before any authorized change.

A standalone file without a project uses the distribution's pinned environment,
no package dependencies, UTF-8, the [canonical formatter](toolchain.md#formatting-and-edits),
all advisory rules at warning level, proof tests derived from declarations,
a 512-unit search budget per step, depth 8 and the default foundation. Use
the same defaults for omitted optional project settings. Missing imports or
an unprovisioned backend remain errors. No automatic network access, manifest
creation, lock refresh, plugin discovery or implicit user configuration.

## Manifest

Use one UTF-8 TOML file. A minimal project declares schema 1 and a package
name and version. This example also selects optional settings.

```toml
schema = 1

[package]
name = "Bounds"
version = "1.0.0"

[dependencies]
Order = { path = "vendor/Order", version = "1.2.0" }

[search]
budget = 512

[lint.levels]
"lint.notation" = "error"

[test]
cases = ["tests/inclusion.json"]

[paper]
bibliography = "references.bib"
```

| Field | Accepted values |
| --- | --- |
| `schema` | Integer 1. A new incompatible schema needs a migration. |
| `package.name`, dependency key | One ASCII identifier starting with a letter followed by letters, digits or underscores. Case sensitive. |
| `package.version`, dependency `version` | Exact three-component decimal version. Each component is 0 or starts with a nonzero digit. No ranges, pre-release or build suffixes in v1. |
| `dependencies` | Map of local packages with exactly `path` and `version`. Each path names a directory under this root. No self reference. P02 checks the entire graph and rejects cycles and version conflicts. |
| `search.budget` | Integer from 0 to 4096. A zero budget disables search. Exhaustion leaves an obligation. A permitted explicit override enters the fingerprint. |
| `lint.levels` | Map from exact advisory IDs in the [rule catalog](toolchain.md#diagnostic-rules) to `off`, `warning` or `error`. Mandatory errors have no override. |
| `test.cases` | Nonempty ordered array of distinct relative paths to inert test records. Without this key derive proof cases from project declarations. A zero-case run fails. |
| `paper.bibliography` | Relative path to an offline bibliography. Missing cited data fails paper generation. |

Reject unknown, duplicate, ill-typed and out-of-range settings. No field can
enable arbitrary execution, authorize axioms, disable comparison, relax a
release threshold or declare a proof verified. The trusted policy and allowed
toolchain come from the provisioned distribution and explicit review.
Expose the same effective settings, origin, root and configuration digest to
all clients. Bind raw manifest bytes and effective options separately. Stable
identities omit absolute checkout paths and include package-relative names.

## Resolution and lock

`init` creates a minimal manifest and matching lock in an explicitly selected
directory. Derive a valid package name from the directory or require an explicit
name. Refuse existing project files. A deliberate `build --lock` resolves
approved local inputs and writes a new lock after validation. Ordinary commands
open both files read-only. Reject missing, incompatible or stale locks before
checking a project. A failed write must leave the old project recoverable and
no partially updated pair may be accepted.

Use versioned, deterministic `lath.lock` data with sorted package identities,
relative paths and lowercase SHA-256 over exact file bytes. Record the root
manifest digest, the ordered dependency edges, each dependency's name,
version, manifest and full source inventory with digests. Include compiler,
adapter and protocol versions and hashes, Lean toolchain, Mathlib commit,
transitive import digests, platform profile, verification policy, options
and paper tools. P02 fixes the serialization and tests that relocation
preserves the lock. The mutable root manuscript revision belongs in the
snapshot so ordinary editing does not rewrite the dependency lock. Reject
missing or additional dependency files, conflicting resolutions and unsafe
paths. Matching a digest cannot authorize an unreviewed dependency.

Verify with standalone, nested and relocated fixtures, two local packages,
malformed settings, policy suppression attempts, interrupted writes and
single-field mutations. Require matching diagnostics across the CLI,
language server and JSON session. Compare project and lock bytes before
and after every read-only workflow.

## Offline preview

Use the provisioned Linux x86-64 GNU distribution, including its Lean
executable on `PATH` and its approved import tree. The project directory
must already exist. The examples use an absolute path without dot segments.

```sh
mkdir Study
lath-preview init "$PWD/Study"
printf 'define one : ℕ = 1\n' > Study/Base.lath
lath-preview build "$PWD/Study"
printf '{"target":"Study/Base.lath"}\n' | lath-preview project
```

- `init DIR [--name NAME]` validates the new package and its existing
  manuscripts, sets version `0.1.0` and creates both metadata files. When
  omitted, the package name is the directory name.
- `build DIR` compiles the locked graph in memory. After deliberately
  changing dependencies or the manifest, use `build DIR --lock` to
  reconstruct the root lock. Validate any locked descendants first.
- `project` reads one JSON object from stdin with a required `target` and
  optional `root` and `budget`. It calls the shared read-only
  `packages::resolve` service. A standalone manuscript uses its file name
  as the relative path, a single module and null manifest and lock fields.
  The `settings` and [`modules`](modules.md) probes expose individual stages
  for differential tests. Neither establishes project integrity.

These preview commands emit one UTF-8 JSON object with or without `--json`.
A successful link exits 0 with `complete: true`, `proofState: "unchecked"`
and `verified: false`.
The ordered module records are typed compilation artifacts. No Lean
certificate is produced. An error returns only `error`, with an offset and
message. Invalid input, stale or missing locks (`package.lock_mismatch`),
conflicting resolutions (`package.conflict`), interrupted or invalidated
inputs and unsafe paths exit 2. An unavailable or changed distribution
(`package.environment`) exits 3.

### Local graph

Discover all `.lath` files recursively in each package, using the
[module path and visibility rules](modules.md). Empty packages are
allowed. A dependency owns its whole subtree. Only declared, disjoint
dependency directories can introduce a nested project. Require the exact
package name and version on every edge. Reject a package name repeated
on its own dependency path. Elsewhere accept multiple copies only with
identical pins throughout the closure. Link one representative per name
using its lexicographically first root-relative path.

For the example manifest above, `vendor/Order/Base.lath` defines the
module `Base` inside `Order` unless a header chooses another name. Use
`import Order.Base` and `Order.Base.one` from `Bounds`. Inside `Order`,
write `import Base` and `Base.one`. A short exported name like `one` must
be unambiguous. Import only direct dependencies and reject a spelling
that could also denote a local module. Graph identities always include
the package, for example `Order.Base.one`. Use the same deterministic
module schedule even for unused packages.

Reject symlinks, hard links, devices, non-UTF-8 names, control characters,
colons, backslashes and ASCII case aliases. Skip only a repository's
top-level `.git` directory. A configured test or bibliography path cannot
enter that excluded directory, name project metadata or cross into a
dependency. Bound traversal to 48 directory levels,
16,384 entries and 128 package occurrences including the root. Each
package may have up to 4,096 manuscripts. Allow 4,096 bytes per relative
path, 4 MiB per input, 32 MiB of manuscripts and 128 MiB of total inputs.
Before writing, check the resulting total including the new manifest on
initialization and substituting the proposed lock size for the old one.
Reject unstable identities or bytes on reread through held directories.

### Lock encoding and snapshot

Encode canonical JSON as compact UTF-8, with sorted object keys, no
optional escaping of Unicode and no trailing whitespace. Append a single
LF only for the lock file. SHA-256 digests use lowercase hexadecimal.
Reconstruct the expected bytes from declared and provisioned inputs.
Never use a lock to discover paths or execute code. Compare every byte,
including the final LF, before linking on a read.

| Field | Encoding |
| --- | --- |
| `version` | Integer 1 |
| `root` | `name`, `version`, `manifestSha256`, `settingsSha256`, `dependencies`. Hash exact TOML bytes and canonical effective settings without session overrides separately. Each edge has `name`, `path`, `version`, ordered by name. |
| `packages` | Array ordered by package name. Use the same fields as `root`, plus sorted root-relative `paths` and a `files` map from package-relative file names to SHA-256. Include all regular files, including binary data, excluding the separately pinned manifest and declared descendant packages. A child lock is optional. If present, check it as a separate root and include its digest. |
| `environment` | `compiler` identifies the running executable. `adapter`, `protocol`, `toolchain` and `mathlib` pin the Lean adapter sources, protocol, toolchain files, Lake files and Mathlib revision. `imports` binds the roots, module count and exact [approved inventory](../../crates/lath/package-imports.sha256), including the Lean executable and shared libraries. Validate the actual files and search paths offline. `platform`, `policy` and `options` bind the host, foundation, trust and elaboration policy. `paperTools` is empty until paper tools are integrated and pinned. |

The inventory stores a digest, two ASCII spaces, a relative path and LF
per record, sorted by path. Resolve `.lake/` entries beneath the compiler
checkout and the remainder beneath the actual Lean installation. The
[import reader](../../tests/package_imports.lean) enumerates the 1,945
transitive compiled modules from `Lean`, `backends.lean.Search` and
`Mathlib.Data.Real.Basic`. Use the reversed Lake package order, local build
and Lean library directories. Qualification compares all modules, the
Lean executable and the three required shared libraries against the
approved inventory. No project command can update this approval.

The receipt extends the [module graph](modules.md#result-and-failure-contract)
with `proofState`, `origin`, effective `settings`, `settingsSha256`, `environmentSha256`,
`lock`, `lockSha256`, `revisions` for every physical manuscript and
`inputs` for root manuscripts and present configured case and bibliography
files. `artifacts` records each module and the digest of its canonical
module record. `snapshot` hashes this whole canonical receipt before adding
the snapshot itself or the initialization-only `paths` list. Session
overrides and manuscript edits change the snapshot. Only pinned inputs
change the lock. No host path, timestamp or inode enters either identity.

### Publication and recovery

Cooperating writers hold an exclusive lock on the opened project directory.
Stage and sync each new file there and recheck the input bytes and identities,
old lock and directory. Require Linux `renameat2` support. Install new names
using `RENAME_NOREPLACE`. During initialization, publish and sync the lock
before publishing the manifest. For an explicit refresh, exchange the new
and old locks using `RENAME_EXCHANGE`. Keep both file descriptors open.
Sync the directory, reopen the project as a reader, compare all inputs
and their identities with the original snapshot, and check the exact bytes
and identities of the published metadata. Only then remove the old lock.

On failure, restore the old lock by reversing the exchange or remove new
metadata in reverse order. Check each owned inode and its bytes first.
A later replacement or edit must survive recovery. If rollback cannot
complete, report `package.recovery` and identify a retained original when
available. Inspect the project and any `.lath-*.tmp` files before retrying.
An interrupted installation can leave an orphan lock or staged metadata.
A crash after a durable exchange can leave a redundant backup. Discovery
rejects incomplete metadata. Ordinary readers never repair or clean up.

The directory lock coordinates cooperating writers on this project root.
It cannot serialize changes made through a different root or by unrelated
programs. Rechecking detects changes visible during acquisition and
publication. No sequence of filesystem checks prevents another writer
from changing a name after the last comparison or guarantees recovery
from a persistent storage failure. Use a fresh locked snapshot for each
subsequent operation.
