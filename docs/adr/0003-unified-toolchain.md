# ADR 0003. One mathematical engine for every interface

**Design decision for v1.** The [ledger](../milestones/tasks.toml) controls
implementation. The [language boundaries](0001-language-boundaries.md) and
[independent comparison](0002-semantic-preservation.md) still apply.

## Motivation

At `64542a0` the reference CLI and JSON session already share analysis,
editing and verification code. Rust has a syntax preview, the optional worker
returns structured evidence, and measurements use several development
programs. A formatter reparsing declarations with different precedence or
an editor resolving imports differently from CI could change a research
claim while leaving its displayed proof status intact.

Use Biome's shared syntax for formatting and diagnostics, Cargo's project
and lock workflow and Vite's targeted change notifications as design
precedents. Keep mathematical authority in the checked evidence.

## Decision

Provide one install and one `lath` entry point. Provision pinned Lean, Mathlib
and paper tools explicitly. Rust owns the [project snapshot](../specification/project.md)
and the shared services below. Use one immutable snapshot per operation.
Bind results to the exact revision, options, environment and original claims.
The [command contract](../specification/toolchain.md) defines effects,
diagnostics, compatibility and failure handling.

| Consumers | Shared inputs and responsibility |
| --- | --- |
| Project manager, package manager and build system | Resolve the same settings and lock, symbol visibility and dependency graph. Schedule serial compilation in dependency order. |
| Compiler, formatter and linter | Share one lossless CST, AST, source map, symbol table and typed mathematical IR. Produce layout or rule findings without mutating the snapshot. |
| Proof search and bidirectional translator | Query the same theorem index, scoped goals, typed declarations and proof origins. Preserve explicit evidence on ambiguous reconstruction. |
| Verifier and mathematical auditor | Ask Lean for elaborated Core, instances and kernel proofs. Require independent comparison and transitive inventories before granting status. |
| Test and benchmark runners | Use the same services with pinned inputs, expected outcomes and raw observations. Tell finite experiments apart from proofs. |
| Documentation generator and development server | Subscribe to revision-tagged claims, citations, obligations and invalidations. Drop stale events. |
| Language server, CLI and agent interface | Adapt coordinates and presentation of one diagnostic and result model. Use one revision-checked edit protocol. |

No per-tool parsers, rule engines, policy exceptions or verdict caches.
Keep the specification oracle independent of production lowering. Share
source bytes and declared semantics without deriving expected Core from
the candidate. Keep Python for differential checks during migration.
Use conservative invalidation and full replay on uncertain dependencies.
Measure with the frozen evaluation procedure before claiming improvements.

## Consequences and review

U01 precedes package and command integration. U02 and U03 can proceed
independently once their evidence providers exist. U04 joins them with the
editor path before A05 switches the distribution. This adds public workflows
and a mandatory join. It leaves the existing S01 and K01 ownership and all
mathematical controls intact. Check each interface on identical snapshots,
compare ordered diagnostics and evidence and inject stale responses.
If results differ, withhold verification and keep the prior interface
available for diagnosis. Never fall back to a weaker verifier.

Keep convenience writes and monitoring conditional. Defer rich previews,
extension execution and automatic proof rewriting until their isolation,
review, rollback and provenance requirements can be demonstrated.
