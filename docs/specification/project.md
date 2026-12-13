# Project settings and locks v1

This target contract covers U01 and P02. See the [command contract](toolchain.md)
for effects. The preview compiler still uses the development environment.

## Discovery and defaults

Resolve a file relative to its containing directory. Walk up to the nearest
`lath.toml`. For an explicit project root require the manifest at that root
and reject targets outside it or across nested project boundaries. An unreadable,
malformed or unsupported manifest is a configuration error, even if a valid
parent exists. A sibling `lath.lock` without a manifest is also an error. Reject
symlinks on project paths, absolute manifest paths, drive or network prefixes,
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
