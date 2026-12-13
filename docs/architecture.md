# Compiler architecture and migration

The [roadmap](../ROADMAP.md) orders the work. The [proposed language contract](specification/README.md) defines what a manuscript can express. This document describes how the compiler should preserve that meaning through edits, proof completion, conversion and publication.

## Reference at `8e7b9c5`

[ADR 0001](adr/0001-language-boundaries.md) records the original language choices. The Python CLI runs Lean in a fresh process by default. The opt-in worker reuses imported modules for repeated queries.

The Python forward path parses a document, resolves local reasons, emits Lean and reparses the explicit proof for comparison. The reverse path parses the supported Lean grammar into the same document and reconstructs natural reasons only when the original explicit proof can be recovered. The [round-trip checks](completion.md#lean-import-and-preservation) compare both endpoints. The worker adds exact elaborated type and definition-body comparisons. These checks are conservative. A shared parser bug can still affect both encodings. Examples and negative tests remain important, and the translation has no formal correctness proof.

[MIR v1](mir.md) is a read-only projection of this path. Some document fields still contain rendered terms. The Rust preview partitions UTF-8 bytes into tokens and parses terms and isolated definitions. Neither path yet provides a lossless, recoverable document tree. Unsupported Lean programs produce diagnostics.

### Lean adapter

The [protocol](protocol.md) separates trusted compiler output from the in-memory editor interface. `backends/lean/Main.lean` uses `Lean.Syntax` to constrain the command stream, `Lean.Elab` to elaborate it and a fresh command state over an imported `Lean.Environment` per request. The adapter inspects the checked environment and calls `collectAxioms` transitively. `Meta.ppExpr` uses Lean's delaborator for display. Structured graphs retain implicit information even when the pretty printer chooses notation. A future importer can associate source spans and local goals with expressions through `Lean.Elab.InfoTree`. The present adapter does not reconstruct arbitrary tactics or retain information trees across requests.

`backends/lean/Search.lean` opens the theorem's type with `forallTelescope`. In an isolated `MetaM` state for each of 32 ordered library entries it tries `applyConst`, allowing unification and instance synthesis. It tries local assumptions for propositional premises and reports remaining subgoals. Complete terms must have no unresolved metavariables and pass `check` and `isDefEq` against the target. The catalog bounds coverage. These optional suggestions inspect a successfully elaborated statement. The existing [local search](completion.md) also works on incomplete manuscripts. Only a full check of the proposed replacement establishes verification.

## Implemented migration boundaries

The [Rust correspondence service](specification/correspondence.md) checks
two elaborated endpoints against both an independent interpretation and the
resolved manuscript. Its structural result carries no verification status.
The [Rust document parser](specification/parser.md) uses the bundled grammar.
The [resolver](specification/lowering.md) consumes its complete source tree.
[Module linking](specification/modules.md) supplies imported identities from
direct dependencies. [Theorem retrieval](specification/theorem-index.md)
uses typed obligations and a Lean-checked catalog. Keep [project settings](specification/project.md),
[the worker protocol](protocol.md#lean-adapter) and the original source
revision with the result. A candidate or a local judgment has no proof
authority.

Python still serves the reference CLI and supplies differential tests on
the overlapping grammar. The separate executable [graph](specification/mir.md),
[scope](specification/scope.md) and [paper](specification/paper.md) specifications
are development controls. The [independent Lean comparison](adr/0002-semantic-preservation.md)
and end-to-end verification are required before switching clients.

## Proposed v1.0.0 architecture

**Rust** hosts the full compiler, project manager, CLI, editor services and document generators. **Lean 4** provides mathematical elaboration, environment queries and kernel checking through a versioned local process interface. **Python** supplies the executable reference for the existing language during migration. New language features need independent specification fixtures wherever the Python oracle has no coverage. After provisioning, these paths run offline without a learned model.

### Unified services

[ADR 0003](adr/0003-unified-toolchain.md) assigns tool responsibilities.
Resolve one [configuration](specification/project.md) and freeze the file
inventory before scheduling work. Use the same revisioned query results
for formatting, lint, inspection, project tests, CI, publication and
interactive clients. One query computes structured findings. Human and
JSON renderers consume them without reinterpretation. Each request has
an explicit effect boundary and a cancellation token. A source change
retires prior events, diagnostics and edit permissions for that revision.
Default to a clean serial run until incremental equivalence is established.
Keep the [command and edit contract](specification/toolchain.md) versioned.

### From a manuscript to a checked project

| Boundary | Responsibility | Information that must survive |
| --- | --- | --- |
| Project snapshot | Resolve manifests and locked local packages. Check import cycles, exports, visibility and version conflicts before scheduling modules. | Source and dependency digests, toolchains, options and ordered imports |
| Lossless syntax tree | Tokenize complete files, group declarations and prose, retain invalid regions for recovery. | Exact UTF-8 bytes, half-open byte ranges, trivia, line endings and revision |
| Abstract syntax | Separate mathematical structure from layout, check precedence and binding positions, resolve names against the module graph. | Ordered binders, scope identities, qualified references, branch structure and links to source |
| Mathematical IR | Represent typed terms, definitions, claims, actions, local facts and pending obligations. Ask Lean for types, implicit arguments, casts and instances. | Typed nodes, witness and substitution dependencies, inference origins and unresolved choices |
| Proof construction | Select candidates by mathematical content and local scope under deterministic ordering and work limits. Materialize the chosen proof explicitly. | Goal, context, premises, applied rules, residual obligations and source map for each step |
| Lean adapter | Elaborate the emitted program in an isolated request. Extract declarations from the checked environment. | Types, bodies, universe parameters, selected arguments, direct dependencies, transitive axioms and diagnostics |
| Verification | Compare checked output to a separately constructed typed specification of the source and apply the dependency policy. | A decision and reproducible evidence for every declaration tied to its exact inputs |

Keep the high-level proof even after elaboration. For instance, a mathematical calculation groups ordered comparisons that a nested transitivity term may obscure. Index lemma types by their resolved heads and structure requirements, then check side conditions in the local context. Record why a candidate applies or leaves a goal open. An ambiguous choice stays visible. A failed search says nothing about whether the claim is false.

[ADR 0002](adr/0002-semantic-preservation.md) proposes the independent comparison. It starts from the original input before proof search or editing. A self-consistent translation error could otherwise pass every stage of a round trip. Only a complete comparison, kernel check and dependency audit can authorize a verified result. A failed, interrupted or unsupported check leaves a visible diagnostic.

### Reading Lean

For a supported, trusted input, check the original in the pinned environment. Combine Lean syntax and elaboration information with the checked expression graph to recover scopes, instantiated lemmas and local contexts. Reconstruct a natural reason only when it reproduces the evidence. Otherwise retain a supported structured application. An opaque fallback preserves exact source, environment and location with an explicit limitation. Reject unsupported constructs at their source range. Neither omission nor a guessed proof is a conversion.

Recheck the regenerated endpoint independently. Report mathematical agreement, fidelity of the proof, wording, comment order and exact text separately. Measure the fraction reconstructed naturally alongside overall conversion coverage. A retained fragment alone cannot confer verification.

### One project model for tools and papers

The CLI, JSON interface and language server consume the same revisioned diagnostics and obligations. Translate byte ranges to the negotiated editor positions at the interface. Use recovered syntax for highlighting and provisional diagnostics. Require a complete, unambiguous tree for certification. Format from the lossless tree and check idempotence and mathematical preservation. Trial edits run on a snapshot and report changes to goals, definitions, dependencies and axioms. An atomic write must still match the source revision and preserve unrelated bytes.

The paper generator resolves equation, theorem and bibliography references against that snapshot. It renders prose and mathematical nodes separately, escapes LaTeX data and reports unresolved references. Derive each proof label from evidence for this revision. Keep assumptions, conditional results, conjectures and incomplete arguments visible. Prose and rendered documents carry no independent verification authority.

### Isolation and incremental checking

Reserve resident workers for approved, pinned imports. Start each request with fresh command and elaboration state. A change of toolchain, adapter, options or imported environment requires a new session. Bound work, memory, process lifetime and message sizes. Discard replies after cancellation or revision changes and replace a worker after a timeout or protocol fault. Treat arbitrary Lean code, package scripts and plugins as executable input. Refuse unapproved execution and retain unsupported input for inspection. Process separation alone supplies no sandbox.

Track edges to referenced definitions, proofs, selected instances and the environments searched during resolution. Even a previously unsuccessful lookup can change when a module exports a new instance. Invalidate dependents on edits, deletions and changed imports. When dependency coverage is uncertain, recheck the affected project in full. The [preservation decision](adr/0002-semantic-preservation.md) specifies the evidence required for reuse. Schedule independent modules within measured memory limits. Merge diagnostics and search results in stable source order regardless of worker completion order.

## Migration and rollback

Move one representation boundary at a time. Begin with full document parsing and lossless edits, then scoped lowering and typed mathematical nodes. Replace rendered endpoints in the model before deriving both printers from it. Bring up the Rust worker client and evidence checks before switching CLI, editor and package consumers. Keep schema versions explicit across each transition.

For the existing fragment, run Python and Rust on the same accepted and rejected manuscripts. Compare source ranges, edits, obligations, explicit proofs, claims and axioms. For new forms, review the translation rules and compare against independently authored Lean fixtures. A mismatch blocks promotion until a specification decision and regression test explain it. Keep the previous path selectable during migration, archive its fixtures at cutover and retire duplicate production paths. A backend failure must never trigger a silent downgrade in evidence requirements.

Exercise clean serial builds against incremental and parallel runs, including worker restarts, changed imports, cancellation and stale edits. Reassess defaults using paired cold and warm latency, peak memory and failure rates on representative projects. The historical measurements below cover much narrower workloads.

## Measurements and decisions

The [reference run at 3ddfad3](../benchmarks/results/reference-3ddfad3.json) records the original test and benchmark results, including both conversion directions and local proof search. The initial full suite took 294.74 s. All 16 masked reasons were reconstructed, all 10 corresponding proofs survived each round trip and all four negative controls stayed open. The separate [paired pilot](evaluation.md) is a replay of existing submitted proofs. Its token counts describe source text. No new matched measurement of AI developer token consumption, attempts to repair implementation bugs, success rate or human readability was made. A future comparison needs unseen tasks and the same model, instructions, tools, time and token limits.

The [matched worker run at 34226e1](../benchmarks/results/worker-34226e1.json) used Linux x86-64, Python 3.12.14, Lean 4.19.0 and the pinned Mathlib. Both modes checked `strict_bound` with identical statements and axiom sets. The edit alternated the first step between `hab` and `auto`. Each edit rechecked the **entire document**. Fresh runs preceded the worker. OS caches remained warm. Each repeated timing is a median of three samples on a shared host.

| Operation | Fresh process | Resident session |
| --- | ---: | ---: |
| Verify the unchanged proof | 3032.062 ms | 257.599 ms |
| Edit one step and verify against the original | 2642.737 ms | 256.811 ms |
| Verify and run the additional Lean search | — | 307.859 ms |

- The single worker launch took 11927.234 ms including 7742.545 ms for imports. Its first verification took another 342.547 ms. The CLI launches a new worker per invocation. Use `serve` or a shared `LeanWorker` to amortize startup.
- Within warm verification, parsing and elaboration including kernel checks took 43.356 ms and the audit took 206.028 ms. In the search run, the search itself took 63.543 ms. MIR export including local analysis of a parsed document took 2.282 ms. Nested timings overlap outer measurements. Type inference and kernel checking were measured together.
- The largest completed child's peak RSS was 1243.6 MiB after fresh runs and 2241.1 MiB after both groups. These are cumulative per-child high-water marks. Live procfs samples captured only Python on this host. A total simultaneous memory peak is unavailable.
- In the [syntax comparison](../benchmarks/results/syntax-34226e1.json), Python took 101.366 ms and release Rust 4.773 ms per identical 1161-term batch. Medians cover seven runs after a discarded warmup. Both produced the same trees and canonical text. The interval excludes launch, JSON transfer, comparison and disposal. This measures arithmetic parsing only.

Prioritize profiling imports and the audit before changing the default verifier. The interpreter, imported environment and evidence extraction have separate costs. The earlier reference run had different load and timings. Use the paired samples within each run for comparisons. No declaration-level incremental speedup, large-library throughput or cross-platform result has been measured.

## Reproducing measurements

After building the pinned dependencies as described in the [README](../README.md), run the following commands on an otherwise idle host. Keep versions, input hashes, method and repeat counts fixed. To repeat historical measurements, use the revision named in the file. The reference measurement used the later harness from `956f09f` against the archived `3ddfad3` tree.

```sh
make check-all
python3 -m benchmarks.architecture --repeats 3 > /tmp/reference.json
python3 -m benchmarks.syntax --repeats 7 > /tmp/syntax.json
python3 -m benchmarks.worker --repeats 3 > /tmp/worker.json
python3 -m benchmarks.regression benchmarks/results/worker-34226e1.json /tmp/worker.json --max-ratio 1.5
```

The last command takes an explicit example tolerance. It compares the recorded platform, Python, available Lean versions, benchmark hash, workload, axiom sets and search outcomes. It checks the raw samples and exits nonzero for ratios above the limit. Use a locally recorded baseline on a different host. The same command accepts two syntax reports. Review the raw samples and repeat suspicious results before attributing them to an implementation change.
