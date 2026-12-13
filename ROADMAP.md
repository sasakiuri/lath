# Lath v1.0.0 master roadmap

**Release objective.** A mathematician can write a multi-file argument, check it against the intended definitions and hypotheses, inspect an omitted inference, repair a single step, exchange a supported proof with Lean and produce a LaTeX paper. A reviewer can trace each displayed claim to its formal evidence. The same rules apply to human and agent submissions. Ordinary use needs no model service.

This is a development plan. The [current implementation and restart guide](STATUS.md) and [measured reference](docs/baseline/8e7b9c5.md) describe what has actually run. The [v1 language contract](docs/specification/README.md), [architecture](docs/architecture.md), [evaluation protocol](docs/evaluation.md) and [release gates](docs/release/v1.0.0.md) describe the target.

## One toolchain for research

Use one `lath` installation and shared mathematical services across commands,
editors and agent sessions. Start with a single file and defaults. Move to
[locked local projects](docs/specification/project.md) without changing the
language or verification rules. The [command contract](docs/specification/toolchain.md)
specifies read-only checks, explicit writes and migration. [ADR 0003](docs/adr/0003-unified-toolchain.md)
explains the division of responsibility and the separate independent oracle.

## How to begin

Use the [Goal prompt](GOAL.md) for autonomous development. The **only editable source of task status** is [tasks.toml](docs/milestones/tasks.toml). Run `python3 tools/roadmap.py` for current eligibility and the remaining critical path. Inspect an ID with `python3 tools/roadmap.py --task S01`. The [milestone guide](docs/milestones/README.md) defines status transitions, planned commands, decisions, risks and measurable handoffs.

## What a release must demonstrate

Use a research argument such as the [inclusion and positive image example](docs/specification/README.md#a-manuscript-on-paper). Define the function and set in one module. Prove the bound in a second module, using inclusion to establish the missing premise. Reverse the inclusion in a trial edit and require the original task comparison to fail. Inspect the evidence and dependency change, restore the proof, round-trip it and typeset the project. Repeat with a missing premise. The draft, generated paper and agent response must agree that a goal remains open.

| Scope | Decision for v1 |
| --- | --- |
| P0, required | A specified typed fragment with real and natural arithmetic, elementary sets and functions, first-order logic, declarative proofs, induction, cases, contradiction, honest claim states and authorized conditional assumptions. Preserve standard symbols and mathematical method names. |
| P0, required | Rust host with lossless syntax, scoped mathematical nodes, deterministic diagnostics, proof construction and provenance. Lean elaboration, kernel verification, independent meaning comparison and complete transitive audit. Keep Python as a migration oracle. |
| P0, required | Checked natural and structured bidirectional conversion within the declared subset. Preserve opaque source separately and report unsupported constructs. Support local locked packages, namespaces, visibility and status-aware LaTeX. |
| P0, required | Unified offline CLI, shared defaults, formatter, linter, mathematical test runner, read-only CI, JSON agent tools, revision-safe trials and repairs, highlighting, basic language server, conservative incremental checks, documentation, native Linux distribution and independent qualification. |
| P1, conditional | Extensible mathematical structures, richer binders and proof methods, native macOS and Windows, project convenience commands, safe layout fixes, watch and benchmark comparison. Record the impact and mitigation of every deferral. |
| P2, additional | HTML, interactive development previews, dependency visualization and parallel scheduling. Keep the serial verification path as the reference. |
| Post-1.0 | Independent foundations, verified compilation, self-hosting, broader decompilation, unrestricted automation, free prose, a browser workspace, plugins, advanced repairs and registry operations. Preserve interfaces for future experiments. |

A failed proof search leaves a goal open. A kernel verdict establishes acceptance of the submitted Lean declaration. Matching the intended mathematics requires the [separate comparison and mutation checks](docs/adr/0002-semantic-preservation.md). No performance target overrides the [ten invariants](docs/release/v1.0.0.md#invariants-with-veto-power).

## Delivery sequence

These labels group work by outcome. A milestone number does not imply a published version or a global barrier between independent tasks.

| Milestone | Task groups | Result needed for downstream work |
| --- | --- | --- |
| v0.1 | B01–B03, E01 | Measured Python, Lean and Rust controls, qualification runner and evidence schema |
| v0.2 | S01–S03 | Normative judgments, scoped representation and public typing and substitution tests |
| v0.3 | K01–K03 | Isolated Lean checks and complete typed evidence for the original task |
| v0.4 | R01–R04 | Rust compilation of explicit documents under differential and independent tests |
| v0.5 | N01–N03 | Search by mathematical content, checked completion and transparent failure |
| v0.6 | T01–T03 | Verified conversion with explicit coverage boundaries |
| v0.7 | U01, P01–P03, D01–D02 | Reproducible packages and a linked mathematical paper |
| v0.8 | A01–A05, U02–U04 | Lint, mathematical tests, CI, repair, agent and editor workflows, incremental checking and Rust distribution |
| v0.9 | Q01–Q04 | Frozen public contracts, performance rehearsal, license and build inventory, validated signed evaluation plan |
| v1.0.0-rc.1 | C01–C05 | Reproduced candidate, three independent evaluation tracks and external review |
| v1.0.0 | V01 | Evidence-backed decision for the unchanged payload |

## Dependencies and critical path

Edges point from prerequisite to consumer. The ledger stores every immediate predecessor. Export the full graph with `python3 tools/roadmap.py --dot`. At the planning baseline the longest remaining chain has **69 relative work units**. E01 and S01 tie at the first join. Both must finish. This initial estimate assumes parallel staffing, counts each unfinished task at full weight and excludes external wait times. Recompute it after every ledger change.

```text
E01 ─┐
     ├→ S02 → S03 → K02 → K03 → R04 → N02 → N03 → A01 → A02
S01 ─┘                                                      │
      V01 ← C05 ← C03 ← C01 ← Q04 ← Q02 ← A05 ← A04 ←───────┘
```

| Parallel work | Join and coordination |
| --- | --- |
| E01 runner and S01 language decisions | Share a fixture schema. Their outputs feed S02 and U01. |
| R01 parser, D01 paper tree and S03 scope analysis | Start after S02. K01 and R03 can proceed on the protocol separately. K02 joins S03 and K01 to compare typed meanings independently on public cases. |
| N01 indexing, T01 importer and P01 namespaces | Share resolved identities. T01 also needs K02. Generated proofs, fallback and packages join explicit checking at R04. |
| T03 reconstruction, D02 LaTeX, A01 agent API and A03 invalidation | Work on disjoint consumers. A04 joins repair, incremental checks and paper tooling. U02 uses checked evidence and U03 exercises converted projects. U04 joins both with A04 before A05. |
| Q01 contracts, Q02 profiling and Q03 reproducibility | Use public inputs. Q04 requires all three, a clean public rehearsal and validation of the independently signed plan and split before any scoring. |
| C02 correctness, C03 understanding and C04 performance | Isolate data, reviewers and runners. At C02 a separate reviewer writes and checks Lean targets and mutations for every judgment. C05 requires all three tracks on the identical candidate. |

The unified toolchain adds four mandatory tasks. In the revised graph,
a longest path through T03 and P03 continues through U03 and U04 before
the distribution switch. U01 can run alongside S02 after E01 and S01.
Recompute the live path from the ledger. The earlier diagram records
the planning baseline only.

The critical path is sensitive to the cost of independent interpretation, typed import coverage and reader recruitment. Defer optional scope before reducing evidence. The [decision packet](docs/release/v1.0.0.md#evidence-for-one-candidate) must account for every mandatory gate. A stable tag or public announcement is a separate operation.
