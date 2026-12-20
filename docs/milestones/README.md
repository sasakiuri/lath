# Implementation plan by milestone

Read the [master roadmap](../../ROADMAP.md) for scope and [tasks.toml](tasks.toml) for exact task edges, evidence, acceptance tests and commands. Milestone numbers are planning labels. An individual task may start as soon as its own prerequisites are Done. A mandatory development milestone closes only after all its P0 tasks and earlier P0 milestones close. An open milestone may provide reviewed inputs to parallel branches.

## Feature milestones

Prioritize [FM1 through FM4](formal-math.md) to reproduce concrete Lean
proofs from both OpenAI (OA) and Anthropic (RP). Each track can advance
as its dependencies close. An FM milestone requires both tracks.
Use `python3 tools/roadmap.py --features FM1` for the first stage.

The versioned plan starts with [v0.9 through v0.14](features.md) for proof editing and follows
[v0.15 through v0.30](research.md) from reusable mathematics to a paper
that another reader can check offline. The [Lean comparison plan](lean-parity.md)
in v0.31 through v0.50 extends these features to mathematical proof
development across Mathlib. Begin its reference inventory alongside v0.9.
Run `python3 tools/roadmap.py --features` to see each task and its
outstanding dependencies. Add a version such as `--features v0.22` to
inspect one milestone. The ledger uses P2 for features outside the frozen v1
release requirements. Within each feature milestone, every listed task
must reach Done and its demonstration must pass. Use the same evidence
and review process below. Each task delivers its planned verification
suite. Keep the existing v1 behavior available when introducing new syntax.

## Development and release decisions

Mandatory development milestones cover v0.1 through v0.8. Run `make check-development`
to check the mandatory development rows and ordinary regressions on the
same revision. A failed check or an incomplete development row prevents
a pass. Keep the mathematical invariants in force throughout development.

Rows assigned to `Release` belong to a separate checklist. Development
tasks cannot depend on them. A release requires all mandatory rows across
both groups, independent evidence and a reviewed decision. The two groups
share one task ledger and one set of status transitions.

## Operating the ledger

Use Python 3.11 or newer. From the repository root run the following.

```sh
python3 tools/roadmap.py
python3 tools/roadmap.py --development
python3 tools/roadmap.py --parity
python3 tools/roadmap.py --task E01
python3 tools/roadmap.py --json
python3 tools/roadmap.py --dot
python3 -m unittest -v tools.test_roadmap
```

Each record has a unique `id`, `title`, `priority`, `milestone`, immediate `dependencies`, `status`, measurable `acceptance`, verification command `verify`, evidence path `evidence`, tested SHA `commit`, remaining work or decision `issues` and relative effort `weight`. Blank evidence or commit means there is no record yet. Use weights 1 for a small replay, 2 for assembly, 3 for a contained feature, 4 for an integration and 5 for a broad change. They estimate effort and assume independent staffing. They do not predict elapsed time or include reviewer availability.

`--parity` counts each checkpoint and its transitive feature prerequisites
once per checkpoint. The sets overlap. The counts track work and cannot
establish mathematical parity. The listed next steps are Ready or eligible
Pending tasks on the path to EQ02.

The DOT export represents the full graph for Graphviz. A dashed node is optional. Blue nodes show one longest remaining mandatory path.

The checker rejects invalid records, duplicate IDs, missing dependencies, cycles, premature status changes, mandatory dependencies on optional tasks and P0 tasks outside the dependency closure of V01. It calculates the longest weighted remaining P0 path with lexicographic tie breaking. It checks evidence file presence and SHA format. Independently verify the Git object, evidence contents and acceptance criteria. The utility never runs the commands stored in the ledger.

| State | Entry and exit |
| --- | --- |
| Pending | Unstarted. Promote to Ready after all direct dependencies are Done. The checker reports eligible rows even before promotion. |
| Ready | Dependencies complete and no known blocker. Claim one task by recording owner, base SHA, worktree and scope in `issues`. |
| In Progress | Record decisions, partial work, exact next step and failing control before handoff. Commit implementation and tests before promotion. |
| Blocked | Record the specific obstacle, missing evidence or external decision, owner and unblock condition. Continue independent work. |
| Implemented | Record the full implementation SHA. Run the task command and adversarial cases against that revision. |
| Verified | Link a nonempty repository evidence file with command, input hashes, outputs and review findings. Recheck dependencies and documentation. |
| Done | Acceptance, verification and review complete. Only this state unlocks dependents. Preserve any residual limitations. |
| Deferred | Optional only. Record scope impact, mitigation and trigger for reconsideration. Revisit at Q01. |

On a regression reopen the affected task and invalidate dependent claims in the same ledger change. Move affected descendants to Pending or Blocked, retaining prior evidence as dated history. Commit ledger updates separately from the tested changes to avoid self-referential SHAs.

**Verification command availability.** B01–B03, the roadmap checker and the existing [repository checks](../../AGENTS.md#checking-a-change) run today. See the [E01 public evidence schema](qualification.md) for suite registration and replay. E01 and S01 have focused bootstrap commands. Every later `python3 tools/qualify.py run ID` command is a required future suite, implemented with its owning task. E01 must reject unknown IDs, empty test selection, missing artifacts and skipped cases. Each suite must exercise its ledger acceptance criteria and record the command and observations, including externally signed reports for human review. The runner must have an explicit allowlist of suites and never execute a command from the ledger. A missing suite blocks verification.

## v0.1 · Establish the reference

**Inputs and objective.** Use a pinned Python checkout, Lean, Mathlib and Rust to distinguish measured behavior from desired extensions.

**Sequence.** B01 runs the existing suite. B02 replays paired proofs and wording controls. E01 builds the qualification harness with versioned results and fail-closed fixture selection.

**Decision and risk.** Archive the Python behavior of this subset. A tiny green arithmetic corpus cannot qualify a new mathematical domain.

**Exit.** Reproduce the [reference and proof controls](../baseline/8e7b9c5.md) and run E01's positive and six rejection classes. Advance with a runner that cannot turn missing evidence into a pass.

## v0.2 · Define meaning before lowering

**Inputs and objective.** Use B02 and the proposed [language contract](../specification/README.md) to define a testable meaning for each proof action. The harness is required for qualification.

**Sequence.** S01 decides syntax, coercions, structures and claim states. S02 fixes typed nodes, source identities and schema compatibility. S03 exercises binding and substitution against a separate oracle.

**Decision and risk.** Distinguish binder identity from spelling, and type declarations from set membership. Shared lowering can hide a coordinated translation error.

**Exit.** Cover every production with a positive and a rejection case. Exercise each judgment on public examples and mutations. Require zero disagreements on 10,000 substitution cases. Hand the checked specification to the adapter and Rust teams.

## v0.3 · Check the intended theorem

**Inputs and objective.** E01 enables adapter hardening. K02 depends on S03 for the typing and scope rules and K01 for checked declaration evidence. Use public tests of [ADR 0002](../adr/0002-semantic-preservation.md) so development can proceed without access to the blind evaluation or advance reviewer submissions.

**Sequence.** K01 versions the evidence protocol and isolates requests. K02 uses a separately implemented interpretation of the original input to compare expected typed terms with both elaborated endpoints. Never derive expectations from production lowering or generated source. K03 audits dependencies, obligations and explicit axiom policy.

**Decision and risk.** Specify exact structural comparisons and the limited uses of definitional equality. Do not let implicit instance changes, malformed responses or valid proofs of different claims pass.

**Exit.** Detect all changed targets and incomplete audits, including correlated printer mutations, with no state leakage in 100 requests. Require evidence for every declaration before enabling the Rust verifier.

## v0.4 · Compile explicit manuscripts in Rust

**Inputs and objective.** Start R01 after S02 and R03 after K01. Join the two paths at R04 after K03. Preserve the Python oracle during migration.

**Sequence.** R01 groups lossless tokens and recovers invalid syntax. R02 lowers scoped terms. R03 implements the bounded worker client. R04 emits explicit proof programs, origins and verified outcomes.

**Decision and risk.** Use byte spans internally and convert at the editor boundary. A valid-looking partial tree must never be certified.

**Exit.** Reconstruct every original byte, survive 10,000 malformed inputs and 100 worker restarts, and obtain zero unexplained differences from shared or independently reviewed fixtures. Only explicit proof compilation is promoted here.

## v0.5 · Complete a mathematical inference

**Inputs and objective.** R02 and K01 allow indexing before explicit compilation is complete. Require R04 before accepting a generated proof.

**Sequence.** N01 indexes types and premises. N02 derives rules of logic, arithmetic and embeddings. N03 records reasons, arguments, work limits and residual goals. O01 and O02 are conditional extensions.

**Decision and risk.** Keep [mathematical wording](../naming.md) consistent. A named method constrains the inference. Never add a missing premise or confuse resource exhaustion with falsity.

**Exit.** Reproduce ordered candidates on 50 open goals in three fresh runs. Exercise all 42 current phrases with valid and invalid applications. Test absent evidence for rules with premises and inapplicable goals for premise-free laws. Replay every success before allowing import to select the wording.

## v0.6 · Reconstruct Lean mathematics

**Inputs and objective.** K02 and R02 supply typed targets. T01 can proceed alongside N02. Preserve the author's meaning even when a natural rendering is unavailable.

**Sequence.** T01 obtains declarations and provenance in isolated, approved environments. T02 implements the structured representation, explicit fallback and unsupported diagnostics. T03 combines that evidence with N03 to recover a mathematical presentation.

**Decision and risk.** Retain original evidence on ambiguity. An arbitrary Lean command can execute code. Keep unapproved input inert. Distinguish verified coverage from the natural proportion.

**Exit.** Exercise all four [conversion outcomes](../specification/README.md#p0-conversion-and-evidence) on public pairs and report [real Mathlib examples](../mathlib-sample.md). Require 100% semantic preservation in both directions within the declared scope, zero silent losses and explicit outcomes elsewhere. Hand qualified import and export to project tests.

## v0.7 · Check a project and typeset a paper

**Inputs and objective.** S02 enables a document model and R02 enables module identities. U01 can start after E01 and S01. Its shared settings feed P02 and A01. P03 also requires T03. Demonstrate one usable research workflow.

**Sequence.** U01 resolves defaults and explicit project settings. P01 resolves module names and access. P02 locks local packages and transitive imports. P03 checks project conversions. D01 binds sections, citations and formulas to the same nodes. D02 renders status-aware LaTeX. O05 extends this work in v0.14.

**Decision and risk.** Use immutable local dependencies, explicit visibility and an offline bibliography. Retain the proof state on each rendered claim. A changed dependency or stale rendering could present an unfinished claim as proven.

**Exit.** Prove settings agree across entry points and reject policy overrides. Build two packages in two roots, check all public project claims over three serial runs and typeset the two-file fixture with zero broken references, altered formulas or status errors. Send the project and paper to the editor and installation suites.

## v0.8 · Make editing and repair dependable

**Inputs and objective.** N03 and R03 provide a common proof interface. P02 provides project identity for repairs and invalidation.

**Sequence.** A01 versions the CLI and JSON contracts. A02 adds revision-checked local trials. A03 compares incremental and serial outcomes. A04 ships formatting, highlighting and language server support. U02 consumes audited declarations for lint. U03 uses P03 and A01 to test all nine mathematical test classes. U04 joins both with A04 for the read-only CI path. O06–O08 remain optional. O09 joins the v0.14 preview. See the [command matrix](../specification/toolchain.md) for the boundaries between P0, P1 and P2.

**Decision and risk.** Use conservative invalidation and full rechecking whenever an input is uncertain. Reconcile Unicode ranges, cancellation and races before trusting a write.

**Exit.** Require negative and positive controls for every lint rule, complete test inventories and eight CI stages on one snapshot with zero false successes. Zero unauthorized edits or discrepancies across the fault matrix and 1,000 edits. Reformat twice without changes. Reproduce all CLI and editor transcripts and archived aliases.

## Release checklist outside development milestones

### Contracts and rehearsal

A05 requires the paper, project conversion, editor and unified CI paths.
Demonstrate the release runtime without Python, network or model access
after provisioning. At Q01 freeze the public contracts, trace every
mandatory task and record each conditional disposition. Combine that
review with the B03 baseline at Q04. Run the full public rehearsal.
Use public controls to detect substitutions and overlapping evaluation
cases. Keep private inputs sealed until C01.

### Independent qualification

**Inputs and objective.** Q04 provides the rehearsed input set. Keep all release evidence tied to one immutable source and payload.

**Sequence.** C01 binds the frozen evaluation manifest to the candidate, checks the public and private splits, and seals and reproduces artifacts. C02, C03 and C04 independently score correctness, usability and performance. In C02 a separate reviewer writes the expected signatures, bodies, structures and allowed dependencies directly in Lean and checks at least one pair and one mutation per judgment. C05 commissions independent review of the exact candidate, including the trust boundary, negative controls and reports. C01 requires the locked build recipe, matching inventories and offline installation transcripts. C04 retains the public workload controls and all frozen time, memory and serial equivalence limits. C05 includes a review of licenses, corresponding sources, notices and redistribution rights.

**Decision and risk.** Require independent custody and reviewers. A failed audit or exposed blind split cannot be repaired by changing a cutoff or quietly retesting the same material.

**Exit.** Require every [A, B and C criterion](../evaluation.md), two clean runners per target and a signed audit with zero unresolved blockers. Record failures publicly. Issue a new candidate identity after any material change and renew affected evidence.

### Release decision

**Inputs and objective.** After C05, V01 checks the exact audited payload against the [15 release gates](../release/v1.0.0.md).

**Decision and risk.** Preserve the candidate's mathematical content, binaries and dependencies. An unreviewed rebuild creates a different candidate. The decision packet and provenance can live outside the payload.

**Exit.** Require 15/15 complete gates, all P0 work Done and the independent approval record. Stop at the release-ready bundle. Publication is a separate authorized operation. F01 covers independent foundations, F02 studies broader automation and F03 assesses a registry and F04 examines a browser workspace, extensions and advanced repairs.
