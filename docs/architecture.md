# Compiler architecture and migration

[ADR 0001](adr/0001-language-boundaries.md) records the audit of the Python implementation and the language choices. Startup costs favor the default one-shot CLI for occasional verification. For repeated queries in an editor, the opt-in worker can reuse Lean imports. The Rust preview will grow one feature at a time under differential tests. Python remains the reference for language behavior and verification policy.

## Representation boundaries

| Layer | Present implementation | Boundary to preserve |
| --- | --- | --- |
| Source | UTF-8 manuscript, SHA-256 revision and line-oriented edits | A revision identifies the exact input to a repair. |
| Concrete syntax | Rust tokens partition bytes, including comments, spaces and line endings. Python retains source text separately. | Token spans are half-open byte ranges. A full lossless syntax tree still needs grouping and recovery for incomplete input. |
| Abstract syntax | Python parses both restricted languages into `Document` and parses arithmetic into `Expr`. Rust parses terms and isolated definitions. | Preserve binder order, grouping, actions and branch structure independently of formatting. |
| Mathematical IR | [MIR v1](mir.md) exports typed expressions, scope IDs, claims, branch goals and inference origins. | Keep mathematical notions visible, including witness dependencies and the reasons for a step. |
| Elaborated Core | The Lean worker serializes checked `Expr` graphs, universe arguments, de Bruijn indices and instance applications. | Lean owns dependent typing and definitional equality. Display text can change independently of the graph. |
| Proof | The local checker records obligations and produces explicit proof source. Lean returns selected elaborated bodies and dependencies. | Every inferred step needs evidence. A proof candidate and a verified declaration have different statuses. |
| Verification | Both paths ask Lean to check declarations and independent examples for their statements and definition bodies. | Require the original claim, complete audits for all declarations and the [axiom policy](spec.md#4-scope-of-conversion-and-verification). |

The current forward path parses a document, resolves local reasons, emits Lean and reparses the explicit proof for comparison. The reverse path parses the supported Lean grammar into the same document and reconstructs natural reasons only when the original explicit proof can be recovered. The [round-trip checks](completion.md#lean-import-and-preservation) compare both endpoints. The worker adds exact elaborated type and definition-body comparisons. These checks are conservative. A shared parser bug can still affect both encodings. Examples and negative tests remain important, and the translation has no formal correctness proof.

MIR v1 is a read-only projection of this path. Some document fields still contain rendered terms. The next migration moves one expression family at a time into scoped nodes, derives both printers from them and checks the existing fixtures, including shadowing, substitution and intentional failures. Keep module paths, dependency identities and source spans distinct from names chosen for display. Preserve an explicit reason when natural reconstruction fails. Unsupported Lean programs currently produce diagnostics.

## Lean adapter

The [protocol](protocol.md) separates trusted compiler output from the in-memory editor interface. `backends/lean/Main.lean` uses `Lean.Syntax` to constrain the command stream, `Lean.Elab` to elaborate it and a fresh command state over an imported `Lean.Environment` per request. The adapter inspects the checked environment and calls `collectAxioms` transitively. `Meta.ppExpr` uses Lean's delaborator for display. Structured graphs retain implicit information even when the pretty printer chooses notation. A future importer can associate source spans and local goals with expressions through `Lean.Elab.InfoTree`. The present adapter does not reconstruct arbitrary tactics or retain information trees across requests.

`backends/lean/Search.lean` opens the theorem's type with `forallTelescope`. In an isolated `MetaM` state for each of 32 ordered library entries it tries `applyConst`, allowing unification and instance synthesis. It tries local assumptions for propositional premises and reports remaining subgoals. Complete terms must have no unresolved metavariables and pass `check` and `isDefEq` against the target. The catalog bounds coverage. These optional suggestions inspect a successfully elaborated statement. The existing [local search](completion.md) also works on incomplete manuscripts. Only a full check of the proposed replacement establishes verification.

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

## Rollout and completion criteria

The [v1.0.0 roadmap](roadmap.md) defines the proposed release criteria for the language. The experiments below can run alongside the reference. Promote a new path only after the preceding criteria hold for its scope.

| Phase | Current state | Completion criteria |
| --- | --- | --- |
| 1. Reference | Baseline saved | Audit the existing code and tests, reproduce the suite and pilot, record raw timings and approve language boundaries in an ADR. |
| 2. Lean | Opt-in worker for the pinned fragment | Check all supported fixtures in both directions. Exercise isolation, cancellation, malformed evidence and negative claims. Verify bounded deterministic suggestions, proof extraction and per-declaration axioms. Reassess defaults with representative latency and memory data. |
| 3. Representations | MIR export and Core evidence | Complete the lossless syntax tree, remove rendered mathematical endpoints from the shared model and drive both printers from scoped nodes. Pass capture, substitution, versioning and semantic round-trip tests, including wrong assumptions and definitions. |
| 4. Rust | Syntax and definition preview | Migrate the document parser, MIR lowering, worker client, CLI diagnostics and revision-checked editor in that order. Compare accepted and rejected inputs, source spans, edited bytes, obligations, checked claims and axioms with Python. Retire each duplicate runtime path after parity and retain archived fixtures. |
| 5. Production | Local sequential agent API | Validate packages, cross-file resolution, indexed search, incremental and parallel builds against full serial checks on large projects. Test cancellation, LSP edits, HTML and LaTeX rendering, packaging and supported platforms including locking and process cleanup. Publish performance and memory limits for those workloads. |
| 6. Research | Open | Publish coverage and failures on a versioned Mathlib corpus. Check a Lath library and formalize language and translation rules with machine-checked proofs. Evaluate a separate verification foundation only if a demonstrated need remains. |

For incremental work, derive a dependency graph from elaborated declarations, including type-class choices and imported definitions. Include exact source and transitive dependency digests, compiler and schema versions, Lean and library revisions, options, budgets and verification policy in cache keys. Invalidate affected dependents on edits, deletions, import changes and any unknown dependency. Recheck fully on missing evidence. Compare every incremental result with a clean build during development. Bound simultaneous workers by measured memory and return results in source order. Today only the imported environment is reused. A changed toolchain, module or adapter requires a fresh session.
