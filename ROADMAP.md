# Lath roadmap

## Next feature milestones

**Start with both [OpenAI math](https://github.com/openai/math/tree/main/lean)
and [Anthropic formal-math](https://github.com/anthropics/formal-math).**
Reproduce two analysis projects in editable Lath. OpenAI's `DaugavetModuli`
concerns a subspace of L¹. Anthropic's invariant subspace project (ISP)
concerns an operator on ℓ². Each has three theorems to check.
The [reproduction plan](docs/milestones/formal-math.md) fixes each source
revision and gives runnable examples.

| Milestone | Demonstration | Tasks |
| --- | --- | --- |
| FM1 | Prove OpenAI's maximum identity and Anthropic's square bound, then check both original references | OA01, OA02, RP01, RP02 |
| FM2 | Recreate each project's three named proofs using the published supporting lemmas | OA03, OA04, RP03, RP04 |
| FM3 | Rebuild OpenAI's 28 solution modules and Anthropic's 11 supporting modules plus Solution from Lath | OA05, OA06, OA07, OA08, RP05, RP06, RP07, RP08 |
| FM4 | Reproduce OpenAI's zeta nonvanishing theorem and Anthropic's 17 zeta23 results with their dependencies | OA09, OA10, RP09, RP10 |

Run `python3 tools/roadmap.py --features FM1`. The OA and RP tasks can
advance independently. Both tracks must pass their own checks to close
each FM milestone. Prioritize the language and library operations these
proofs need. The versioned features below can progress alongside them.

**Long-term goal.** A mathematician who can state, prove, explore and
maintain a result in Lean and Mathlib can do the same in Lath. The
[Lean comparison plan](docs/milestones/lean-parity.md) defines how to
test formal expressiveness, native authorship and interactive assistance.
Use the published proofs as regression examples. Keep fresh comparison
problems separate.

| Development goal | Demonstration |
| --- | --- |
| [v0.9–v0.14 · Write and edit](docs/milestones/features.md) | Choose a proof step, change a dependency and see the correct state in the paper. |
| [v0.15–v0.18 · Reuse results](docs/milestones/research.md#reusable-mathematics) | Find and apply a general Mathlib lemma without specializing its statement. |
| [v0.19–v0.22 · Prove a result](docs/milestones/research.md#the-best-slope) | Fit a line through the origin and prove exactly when the slope is unique. |
| [v0.23–v0.26 · Generalize the proof](docs/milestones/research.md#geometry-and-analysis) | Derive the matrix result and distinguish a stationary point from a minimum. |
| [v0.27–v0.30 · Review and reproduce](docs/milestones/research.md#review-and-reproduction) | Find a counterexample to a bad edit and recheck the corrected article offline. |
| [v0.31–v0.36 · Express Lean mathematics](docs/milestones/lean-parity.md#formal-language) | Define indexed paths, prove a law by induction and explain why a proposed quotient operation fails. |
| [v0.37–v0.38 · Use Mathlib](docs/milestones/lean-parity.md#libraries-and-projects) | Rebuild mathematical modules and use a new Lath theorem in a Lean project. |
| [v0.39–v0.44 · Develop proofs interactively](docs/milestones/lean-parity.md#proof-assistance) | Inspect a dependent goal, find a lemma, repair a proof and share a new method. |
| [v0.45–v0.47 · Write mathematics across fields](docs/milestones/lean-parity.md#mathematical-articles) | Develop new results from algebra to probability, geometry and homology. |
| [v0.48–v0.50 · Compare with Lean](docs/milestones/lean-parity.md#acceptance-criteria) | Reproduce the formal, native and assistance comparisons on a named Lean and Mathlib pair. |

The version numbers give a proposed order. Revisit the next group after
each demonstration. Independent tasks can start earlier when their own
dependencies are complete. Run `python3 tools/roadmap.py --features` for
all groups, `python3 tools/roadmap.py --features v0.22` for one milestone
or `python3 tools/roadmap.py --task H01` for proof selection. Run
`python3 tools/roadmap.py --parity` for comparison checkpoints and
available work across all groups. The
[release checklist](#release-checklist) stays separate.

### Writing and editing

| Milestone | What an author can do | Tasks |
| --- | --- | --- |
| v0.9 | Choose a reason for an open step, preview the edit and check it in place | H01, H02 |
| v0.10 | Rewrite one occurrence with a named equality and inspect each simplification | W01, W02 |
| v0.11 | Prove identities involving negative integers, exact fractions and explicit casts | M01, M02 |
| v0.12 | Bring a Lean proof with intermediate facts into Lath and preserve the chosen premises on export | L01, L02 |
| v0.13 | Jump to definitions and references across modules and see which proofs an unsaved change affects | J01, J02 |
| v0.14 | Read an offline HTML paper and follow a claim back to its source and dependencies during edits | O05, O09 |

### Reusable mathematics

| Milestone | What an author can do | Tasks |
| --- | --- | --- |
| v0.15 | Define functions over arbitrary types and prove equality pointwise | TY01, TY02 |
| v0.16 | Use bounded quantifiers, images and preimages and prove equality of sets | ST01, ST02 |
| v0.17 | State algebraic laws once and reuse proofs for different operations and carriers | AL01, AL02 |
| v0.18 | Search a local Mathlib index by goal and insert a checked citation | ML01, ML02 |

### Finite sums and least squares

| Milestone | What an author can do | Tasks |
| --- | --- | --- |
| v0.19 | Inspect the nonzero assumptions behind cancellation and replay polynomial expansions | AR01, AR02 |
| v0.20 | Define finite families, split sums and reindex by a bijection | FS01, FS02 |
| v0.21 | Track signs and prove when a sum of squares vanishes | IQ01, IQ02 |
| v0.22 | Prove the best slope formula and account for data with every input zero | LS01, LS02 |

### Geometry and analysis

| Milestone | What an author can do | Tasks |
| --- | --- | --- |
| v0.23 | Express projection and orthogonality in finite real vector spaces | VE01, VE02 |
| v0.24 | Use rectangular matrices to prove the normal equations suffice for optimality | MX01, MX02 |
| v0.25 | Give explicit ε–δ witnesses and compare them with Lean limits | LM01, LM02 |
| v0.26 | Derive a quadratic's derivative and justify a global minimum separately | DF01, DF02 |

### Review and reproduction

| Milestone | What an author or reader can do | Tasks |
| --- | --- | --- |
| v0.27 | Search small examples and turn a failing case into a checked refutation | CE01, CE02 |
| v0.28 | Extract a lemma and move it between files with a reviewed patch | RF01, RF02 |
| v0.29 | Compare changes to claims, proofs and prose across human and agent proposals | RV01, RV02 |
| v0.30 | Bundle an article and replay its claims offline in a fresh project | PK01, PK02 |

### Formal language and library coverage

| Milestone | What an author can do | Tasks |
| --- | --- | --- |
| v0.31 | Compare the same claim, proof and editing session against a pinned Lean reference | BC01, BC02 |
| v0.32 | Quantify over universes, form dependent pairs and transport evidence between fibers | DT01, DT02 |
| v0.33 | Infer implicit arguments, define structures and inspect selected instances and casts | EL01, EL02 |
| v0.34 | Define indexed, nested and mutual inductive types and analyze their possible cases | IN01, IN02 |
| v0.35 | Define recursive functions, justify termination and lift operations to quotients | RC01, RC02 |
| v0.36 | Express checked terms and rebuild entire declaration groups in editable Lath | KT01, KT02 |
| v0.37 | Find and use results across Mathlib with their original hypotheses and instances | LB01, LB02 |
| v0.38 | Build mixed projects with Lake and replay the mathematical library module by module | PJ01, PJ02 |

### Interactive proof development

| Milestone | What an author can do | Tasks |
| --- | --- | --- |
| v0.39 | Refine holes, focus subgoals and write dependent inductions and calculations | PS01, PS02 |
| v0.40 | Rewrite under binders and simplify with local or imported rules | SM01, SM02 |
| v0.41 | Solve arithmetic, logical and analytic goals and inspect the generated evidence | AU01, AU02 |
| v0.42 | Publish scoped notation and reusable proof methods in a local package | EX01, EX02 |
| v0.43 | Inspect live proof states, navigate to lemmas and preview checked repairs | ED01, ED02 |
| v0.44 | Recheck large workspaces incrementally and locate slow proof steps | PF01, PF02 |

### Mathematical practice and comparison with Lean

| Milestone | What an author or evaluator can do | Tasks |
| --- | --- | --- |
| v0.45 | Prove universal properties, counting identities and results about dimension | AB01, AB02 |
| v0.46 | Work with filters, complex series, integrals and expectations | AN01, AN02 |
| v0.47 | Construct a free category, change coordinates and induce a map on homology | CT01, CT02 |
| v0.48 | Check full formal coverage and independent native authorship separately | PA01, PA02 |
| v0.49 | Compare proof assistance on matched editing traces and with mathematicians | UX01, UX02 |
| v0.50 | Close measured gaps and repeat all comparisons on the current compatible stable pair | EQ01, EQ02 |

## Current v1 scope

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
| P2, additional | The feature milestones above and parallel scheduling. Keep the serial verification path as the reference. |
| Post-1.0 | Independent foundations, verified compilation, self-hosting, broader decompilation, unrestricted automation, free prose, a browser workspace, plugins, advanced repairs and registry operations. Preserve interfaces for future experiments. |

A failed proof search leaves a goal open. A kernel verdict establishes acceptance of the submitted Lean declaration. Matching the intended mathematics requires the [separate comparison and mutation checks](docs/adr/0002-semantic-preservation.md). No performance target overrides the [ten invariants](docs/release/v1.0.0.md#invariants-with-veto-power).

## Development milestones

Run `make check-development` from a provisioned checkout. A development pass
requires every development P0 row to be Done and all ordinary Python,
Lean, worker, Rust, differential and integration checks to succeed.
Preserve the original claims, dependency closures and verification policy.
The ledger command `python3 tools/roadmap.py --development` checks task
completion only. No development result approves a distribution.

These labels group work by outcome. A milestone number does not imply a published version or a global barrier between independent tasks.

| Milestone | Task groups | Result needed for downstream work |
| --- | --- | --- |
| v0.1 | B01–B02, E01 | Reference behavior, paired proofs, runner and evidence schema |
| v0.2 | S01–S03 | Normative judgments, scoped representation and public typing and substitution tests |
| v0.3 | K01–K03 | Isolated Lean checks and complete typed evidence for the original task |
| v0.4 | R01–R04 | Rust compilation of explicit documents under differential and independent tests |
| v0.5 | N01–N03 | Search by mathematical content, checked completion and transparent failure |
| v0.6 | T01–T03 | Verified conversion with explicit coverage boundaries |
| v0.7 | U01, P01–P03, D01–D02 | Reproducible packages and a linked mathematical paper |
| v0.8 | A01–A04, U02–U04 | Lint, mathematical tests, CI, repair, agent and editor workflows and incremental checking |

## Release checklist

The ledger assigns release-only work to `Release`. Keep the B03 measurement
baseline, A05 distribution, Q01 contract freeze, [Q04 public rehearsal](docs/milestones/q04.md),
C01–C05 independent qualification and V01 decision outside development
milestones. The [release decision](docs/release/v1.0.0.md) requires all
mandatory work in both groups and all fifteen gates on one candidate.
Read `python3 -m tools.decision --final` for the outstanding release inputs.

## Dependencies and critical path

The ledger stores every immediate predecessor. Export all edges with
`python3 tools/roadmap.py --dot`. The longest remaining path includes
release work, uses relative effort and excludes external wait times.
Recompute it after each ledger change.

| Parallel work | Join and coordination |
| --- | --- |
| E01 runner and S01 language decisions | Share a fixture schema. Their outputs feed S02 and U01. |
| R01 parser, D01 paper tree and S03 scope analysis | Start after S02. K01 and R03 can proceed on the protocol separately. K02 joins S03 and K01 to compare typed meanings independently on public cases. |
| N01 indexing, T01 importer and P01 namespaces | Share resolved identities. T01 also needs K02. Generated proofs, fallback and packages join explicit checking at R04. |
| T03 reconstruction, D02 LaTeX, A01 agent API and A03 invalidation | Work on disjoint consumers. A04 joins repair, incremental checks and paper tooling. U02 uses checked evidence and U03 exercises converted projects. U04 joins both with A04 before A05. |
| Q01 contracts and B03 baseline | Q04 repeats the public checks on one clean revision. C01 binds the frozen evaluation inputs to the candidate before scoring. |
| C02 correctness, C03 understanding and C04 performance | Isolate data, reviewers and runners. At C02 a separate reviewer writes and checks Lean targets and mutations for every judgment. C05 requires all three tracks on the identical candidate. |

U01 can run alongside S02 after E01 and S01. The development graph
ends at U04. A05 joins it to the release checklist along with A04 and P03.

The critical path is sensitive to the cost of independent interpretation, typed import coverage and reader recruitment. Defer optional scope before reducing evidence. The [decision packet](docs/release/v1.0.0.md#evidence-for-one-candidate) must account for every mandatory gate. A stable tag or public announcement is a separate operation.
