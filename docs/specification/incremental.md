# Conservative incremental verification

The Linux x86-64 GNU library exposes
`lath_preview::incremental::{Session, Snapshot, Ticket}`. Each session owns
a private cache and a Lean worker. Every exchange starts from the approved
import environment with fresh command state. The public result is data for
the caller. The service has no API for importing a result into a cache.

## Inputs and publication

`Session::start(timeout)` authenticates the [provisioned installation](project.md)
and starts the worker using the authenticated absolute path. It checks
the running executable against that path before using any cached result. `Snapshot::new(project, sources, budget)` takes a project
identity, a sorted map from relative editor paths to complete UTF-8 strings
and a search budget in 0 through 4096. A project identity must contain
non-whitespace, fit in 4096 bytes and contain no NUL. Editor paths and size
limits follow the [local module rules](modules.md). Buffer names do not
authorize filesystem reads.

The supported schema is 1. The toolchain string is the trimmed
`lean-toolchain` pin. The ordered foundation is `Classical.choice`,
`Quot.sound`, `propext`, with no additions. A changed schema or toolchain
makes the result unavailable. An invalid project, policy or budget is
rejected. Empty sources and recovery trees fail before choosing a verification
mode. The latter cannot establish that a file is independent.

- `check(&snapshot)` issues and consumes a fresh generation.
  `clean(&snapshot)` discards prior entries, runs serially without reuse
  and retains no result for a future check.
- `begin(&snapshot)` returns a session-local ticket.
  `check_at(&snapshot, &ticket)` can publish once, only for that snapshot
  and only while the generation is current. Another `begin` supersedes a
  pending check even when the bytes are identical. Submitting different
  bytes revokes the ticket. Restoring the original bytes cannot revive it.
- A ticket clone can call `cancel()` or `supersede()` from another thread.
  Cancellation and publication contend for the same slot. Revocation of a
  running check interrupts the active worker. A late reply, duplicate,
  superseded generation or foreign ticket cannot publish a result.
  These failures are unavailable with `incremental.cancelled` or
  `incremental.stale` and empty documents and reuse lists.
- `shutdown()` revokes pending work, closes the worker and clears the
  cache. Subsequent checks report `incremental.closed`. Recovery from a
  lost worker in an open session starts with a new attestation and empty
  cache.

## Fingerprints and invalidation

The version 1 result carries the generation, project, state, verified flag,
diagnostics, inputs, fingerprint, documents, graph, reused paths and
invalidated paths. Source revisions hash the exact bytes with SHA-256.
The top-level fingerprint hashes compact `serde_json` bytes of `inputs`
with sorted keys. Each document fingerprint hashes its `bindings` the same
way. Reuse and invalidation lists are ordered by path. On publication
of an incremental snapshot, every tracked prior path that was not reused
is invalidated, including deleted files and earlier failed lookups.
Aborted checks do not publish that accounting.

Inputs include every revision, scope (project, schema, mode, budget, policy
and toolchain) and session environment. The environment includes the
compiler executable digest, adapter and wire versions and digests, Lean,
Mathlib, Lake and Rust pins, platform, policy, options, defaults, timeout,
search-path digest, grammar, operator catalog and theorem index. The
provisioned import inventory covers 1,945 Lean objects and the pinned
runtime files. The session hashes the installed files at startup. Before
and after checking it rechecks the search environment, absent shadowing
paths, executable location and file stamps (device, inode, size and
nanosecond change time). A live environment mismatch discards the result,
worker and cached entries. An installation must stay immutable during use.

**Independent manuscripts.** If no module or dependency directive occurs,
each file has a separate scope. Its key includes the scope, environment,
path and full source revision. Editing one sibling leaves other keys
intact. Any change inside a file rechecks the whole manuscript, including
negative lookups, proof choices, implicit instances and all declarations.
Only a fully verified standalone document can be reused. All documents
must verify for a verified snapshot. Diagnostics keep their original
locations, augmented at the top level by the document path.

New results come from the production verifier. Admission to the cache
requires complete resolution, independent correspondence, two matching
candidate checks and the [closure audit](audit.md). Four ordered accepted
worker exchanges must have complete, independently validated inventories.
Bindings include resolution, baseline, emission, derivations and evidence
digests. Each root and auxiliary declaration binds the type and body
graphs, selected instance indices together with their graphs, transitive
dependencies and axioms. Its fingerprint also includes the entire input
key, so changing a definition invalidates even an unchanged reference to
it in another declaration. Public evidence digests omit transport IDs and
clocks. The private entry seal covers the exact key and entire record,
including those fields. A seal mismatch forces recomputation. Missing
required verification evidence fails closed.

The combined standalone document records have a 128 MiB limit, measured
as the sum of compact JSON byte lengths. Each request ID and timing counter
is charged 20 decimal digits so retries, timings and cache hits have the
same cost. Overflow yields `incremental.limit` with unavailable state,
no partial documents and no reuse.

**Linked editor buffers.** A module or dependency directive anywhere
selects the local linker for the whole snapshot. Only a complete graph
with exactly matching inputs can be reused. Any changed revision or file
set reruns linking, including unresolved, ambiguous and previously unused
names. In dependency order each document binds the module record, its
declarations with closure and the fingerprints of all searched imports.
A graph failure clears the documents and graph.

**Locked packages.** Use `project(root, budget)` or
`clean_project(root, budget)` for on-disk input. Both reopen the project
through the locked package resolver on every check and leave the lock
untouched. Successful inputs bind the complete package snapshot, source
revisions and lock digest. The manifest identifies the project, so
relocating an identical checkout preserves the result fingerprint.
A missing or stale lock fails closed. Disk checks without an authenticated
snapshot return null for `fingerprint`, `project` and `inputs.project`.
An empty editor map cannot identify the contents of a failed disk check.
Both local and package linking produce at most `incomplete` with
`incremental.link_only` and `verified: false`. Linked proof verification
is outside this service.

A standalone mathematical check cannot resolve an external bibliography.
Editor snapshots containing `cite` or `bibliography` return
`incremental.paper` and remain incomplete. A read-only package check
revalidates the captured inputs after evaluation, including failed linking
and lock checks. A concurrent change withdraws the earlier diagnostic.

## Qualification

Run `python3 tools/qualify.py run A03` on the provisioned profile.
The differential test uses two independent sessions with 180-second
worker timeouts. At each edit it compares incremental output against a
fresh serial check. The comparison keeps every diagnostic, origin,
resolution, graph, proof, dependency, inventory and audit field. Only
generation and cache accounting (checked separately), request IDs and
accepted response timings are removed. The test checks that the serial
worker issues fresh requests and that retained results keep their original
request IDs.

The public seed `0x4C415448A03` generates 50 rounds of 20 distinct edits.
Each round changes a selected premise, adds and removes a sibling,
moves a diagnostic across a UTF-8 comment and CRLF, opens a hole, adds
an unapproved axiom, changes policy, checks arithmetic instances, changes
the toolchain, edits a transitive module graph and submits a false proof
to Lean. Import tests include adding a missing file, resolving a failed
name, changing only the leaf body, changing the domain, introducing and
resolving ambiguity and deleting an import.

Python independently builds all 1,000 ordered input records and checks
their hashes, operation labels, outcomes and hit counts. The expected
totals are 250 verified, 250 incomplete, 450 rejected, 50 unavailable and
150 reused documents. SHA-256 of the ordered UTF-8 `edit` rows with LF
terminators, excluding the `A03 ` prefix, is
`f4e31fcf2f4167beacef9ca0e377b898f47c14b13c927fae065a70f1accbff25`.

Additional controls outside the edit count exercise ticket revocation,
a late real worker result, restart, missing or altered evidence, mutation
of a returned record, proof storage limits, rechecking the same declaration
with natural and real instances, complete graph reuse and locked transitive
package changes. This qualification makes no latency or parallelism claim.
