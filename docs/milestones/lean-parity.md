# Mathematical proof development on a par with Lean

**Goal for v0.50.** Give a mathematician a new definition and an unfinished
proof from a Lean project. They can develop the result in Lath, inspect
each obligation, use Mathlib, recover from failed steps and hand a checked
theorem back to a Lean colleague. They can also start an original library
in Lath, including the notation and proof methods their field needs.

| Question | Evidence required |
| --- | --- |
| Can Lath express the same mathematics? | PA01 covers the kernel language and replays every mathematical declaration on the reference pair. |
| Can an author develop it in Lath? | PA02 requires original proofs in editable Lath across fields, with no embedded Lean or imported solutions. |
| Can the author get equivalent assistance? | UX01 and UX02 compare individual operations, responsiveness and complete writing and repair sessions. |
| Does the comparison still hold? | EQ01 and EQ02 reproduce all three results together and repeat them after a toolchain upgrade. |

These are proposed tests. A pass on one question leaves the others open.
The [roadmap](../../ROADMAP.md#next-feature-milestones) gives the sequence.
The [task ledger](tasks.toml) records dependencies, acceptance conditions,
evidence and the next step. Version labels describe development order.
The [v1 release requirements](../../ROADMAP.md#current-v1-scope) stay separate.

```sh
python3 tools/roadmap.py --parity
python3 tools/roadmap.py --features v0.31
python3 tools/roadmap.py --task BC01
lake env lean docs/milestones/LeanParity.lean
```

The last command checks the public reference **in Lean** on a provisioned
checkout. The planned qualification suites ship with their respective tasks.

## Start here

Start the [OpenAI and Anthropic reproduction milestones](formal-math.md) first.
Use the difficulties encountered there to prioritize work below.
These public proofs remain development examples.

1. **H01 and H02** let an author pick a reason and apply the checked
   edit. Capture the before and after goals. This is the first editing
   operation to compare.
2. **BC01 and BC02** can start the comparison effort during the earlier
   feature milestones. Inventory the reference, then run the same small
   proof and broken edit through both systems. Report unsupported steps
   individually. Begin with two competing hypotheses and a changed goal.
3. **TY01, TY02, ST01 and ST02** supply generic functions, sets and
   extensionality. Use these to start DT01 and DT02. In parallel, extend
   the [46 indexed specializations](../specification/theorem-index.md#pinned-signatures)
   via ML01 and ML02. Keep each lemma's original generality.
4. **After the first indexed type**, pursue kernel representation, library
   access and interactive refinement in parallel. PA01 can finish before
   the new articles. UX01 can run before PA02. UX02 needs both usable
   assistance and native authoring. EQ02 joins all the work.

The main dependencies converge at four checkpoints. Run
`python3 tools/roadmap.py --dot` for the complete graph.

```mermaid
flowchart TD
  core["Typed terms and declarations"] --> lib["Mathlib and mixed projects"]
  lib --> formal["PA01 · Formal coverage"]
  core --> methods["Proof methods and extensions"]
  methods --> articles["New mathematical articles"]
  formal --> native["PA02 · Native authoring"]
  articles --> native
  methods --> editor["Live editing and profiling"]
  editor --> actions["UX01 · Matched operations"]
  native --> users["UX02 · Writing and repair"]
  actions --> users
  users --> repro["EQ01 · Reproduce all results"]
  repro --> upgrade["EQ02 · Repeat on the current stable pair"]
```

The [existing grammar](../specification/grammar.toml),
[Lean import contract](../specification/lean-import.md) and
[editor service](../specification/lsp.md) describe the starting point.
Introduce new constructs under versioned contracts. Keep existing projects
replayable and preserve the [mathematical naming conventions](../naming.md).

## A running proof

In [LeanParity.lean](LeanParity.lean), `Path E a b` is a path from vertex
`a` to vertex `b`. Edges from `a` to `b` have type `E a b`. Define a cost
in any additive monoid. For composable paths prove

$$
w(p \mathbin{\cdot} q) = w(p) + w(q).
$$

Start with the empty path. The goal reduces to $w(q)=0+w(q)$. In the
step case the tail starts at a different vertex. The induction hypothesis
must apply to the remaining path and every composable continuation.
Rewriting with it leaves associativity. Commutativity would be an
unnecessary strengthening of the assumptions.

| Reach this point | Demonstrate in Lath | Try to break it |
| --- | --- | --- |
| v0.32–v0.34 | Change an endpoint along an equality, explain `HEq` and define the indexed constructors. | Remove the equality or join paths whose middle vertices differ. |
| v0.35–v0.36 | Define composition and weight recursively. Reconstruct the declarations and their equations. | Recurse on the same path or replace the chosen addition. |
| v0.37–v0.40 | Find the library laws, inspect the induction hypothesis and rewrite just the tail. | Lose the continuation during induction or assume a commutative monoid. |
| v0.41–v0.44 | Package a simplifier, delete the last proof step and recover it from the editor. | Accept an old suggestion after editing the definition of weight. |
| v0.45–v0.47 | Identify paths of equal length and lift length to the quotient. Extend composition to a free category on the original paths. | Attempt to lift arbitrary cost through the same quotient. |

Two single-edge loops costing one and two have the same length. Their
quotient classes coincide, so a function on these classes cannot recover
both costs. The public file proves this obstruction as well as
`weight_join`, `transport` and `classLength_join`. It distinguishes
refuting a claim from failing to find a proof. Keep this example, the
[least squares article](research.md) and the [ten Mathlib examples](../mathlib-sample.md)
for development only.

## Formal language

**v0.31 · Fix the comparison.** Start with [Lean 4.19.0](../../lean-toolchain)
and [Mathlib `c44e0c8`](../../lake-manifest.json). Record the exact Lean,
Lake, dependency, server, editor client and host versions, options and
imports. Inventory mathematical functionality in core, Mathlib and the
standard editor. Record the corresponding Lath operation, positive and
negative examples, expected observations and owning task. Add rows for
every uncovered feature. The examples on this page are starting cases.

**v0.32–v0.33 · Elaborate mathematical statements.** Support `Prop`,
`Sort u`, `Type u`, universe polymorphism, dependent functions and pairs,
subtypes, local definitions, equality transport, heterogeneous equality
and proof irrelevance. Use Lean's elaborator for expected types,
higher-order unification, implicit arguments, instances, coercions and
definitional equality. Show ambiguous choices and their explicit forms.
Keep strict implicit and instance binders, inherited fields and projections
in the comparison. Inspect the actual term even when its notation is short.

**v0.34–v0.35 · Define new objects.** Cover structures, mutual and nested
inductives, indices, dependent pattern matching, positivity, elimination
restrictions and recursors. Make the motive, impossible branches, derived
equations and generated helpers inspectable. Support structural and
well-founded recursion with explicit decrease obligations. Include
quotients, classical arguments, noncomputable definitions and opaque
declarations with their exact dependency and axiom reports.

**v0.36 · Establish expressiveness by construction.** Give every accepted
mathematical kernel term an editable, explicitly typed Lath representation.
Specify an encoder and decoder, then prove the following properties in Lean
for the scoped representation model.

- For each [universe level](https://github.com/leanprover/lean4/blob/v4.19.0/src/lean/Lean/Level.lean)
  and [expression](https://github.com/leanprover/lean4/blob/v4.19.0/src/lean/Lean/Expr.lean),
  decoding its encoding returns the original up to the documented binder
  renaming and nonsemantic metadata rules. Cover variables, sorts, constants
  and their levels, applications, lambdas, products, lets, literals and
  projections. Model local contexts and substitution. Reject unresolved
  metavariables and loose variables in closed declarations.
- Extend the argument to ordered [declarations and generated constants](https://github.com/leanprover/lean4/blob/v4.19.0/src/lean/Lean/Declaration.lean).
  From a fixed trusted environment, rebuilding each permitted group
  preserves types, bodies, recursion principles, transparency and the
  environment needed by the next group. Identify the fixed primitives.
  Compare the implementation with the model on every constructor and
  real declaration. Publish the remaining assumptions about the adapter,
  compiler and Lean kernel.

Use the [independent correspondence check](../adr/0002-semantic-preservation.md)
and [dependency audit](../specification/audit.md) throughout. Check the
original specification against both endpoints. A printer used by the
production compiler cannot supply the expected answer. A valid proof
of a stronger or weaker statement fails the comparison. Allow only the
existing axiom policy (`propext`, `Classical.choice`, `Quot.sound`).
Holes, untrusted code, extra axioms, hidden assumptions and missing evidence
block verification. Keep the Lean kernel as the final checker.

## Libraries and projects

**v0.37 · Use the full library.** Enumerate the
[pinned Mathlib source tree](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib)
and loaded environments independently. Reconcile every module and
declaration by fully qualified identity, kind, origin and dependency hash.
Include definitions, proofs, instances, private helpers and generated
declarations in the mathematical closure. Report infrastructure such as
build scripts and editor implementation separately. A missing body or
unsupported mathematical dependency stays a visible gap.

Try `congr_arg_heq` at its dependent type, `SetCoe.forall` with its subtype
witness and `Real.tendsto_exp_atTop` with both filters. Search by name,
shape, context and goal. Show the import, inferred parameters, remaining
premises and cost of applying each result. Respect visibility and local
attributes even when a global index knows more.

**v0.38 · Exchange whole projects.** Use locked Lake dependencies and
approved module artifacts. Resolve namespaces, section variables, scoped
notation, attributes and visibility across files. Reconstruct groups in
dependency order with only their predecessors available. Capture proof
bodies at build time if the public interface hides them. Withhold the
original target and its descendants during reconstruction. Compare each
downstream Lean consumer after replacing its upstream module with the
reconstructed version. Rebuild from source offline after provisioning.
Never execute unapproved Lean source, macros or plugins during import.

## Proof assistance

Lean spellings identify reference operations. Present their effects in
Lath using mathematical language, original source locations and inspectable
evidence. Reuse one engine for command line, editor and agent sessions.

| Milestone | Lean reference examples | What the author must be able to do |
| --- | --- | --- |
| v0.39 | `intro`, `exact`, `apply`, `refine`, `constructor`, `obtain`, `cases`, `induction`, `generalize`, `calc` | Work forwards or backwards, name intermediate facts, choose witnesses, focus cases, generalize dependent indices and resume unfinished branches. |
| v0.40 | `rw`, `conv`, `change`, `subst`, `congr`, `ext`, `simp`, `simp only`, `simp_all` | Select an occurrence in a goal or hypothesis, reduce a definition, rewrite under a binder, inspect congruence and discharge or expose each condition. |
| v0.41 | `decide`, `norm_num`, `omega`, `ring`, `field_simp`, `linarith`, `nlinarith`, `positivity`, `gcongr` | Solve finite, arithmetic and order goals and explain the needed signs, casts and denominator conditions. |
| v0.41 | `aesop`, `tauto`, `fun_prop`, `continuity`, `measurability` | Combine search rules, backtrack, set budgets, trace failures and reuse checked applications of domain lemmas. |
| v0.42 | Local notation, macros, attributes, custom elaboration and tactic combinators | Define a binder and a proof method, compose it with others, expose its subgoals and diagnostics, and use it in another package. |
| v0.43 | Lean Infoview, completion, `exact?`, `apply?`, `rw?`, `simp?`, code actions | Inspect goals at the cursor, expand hidden arguments, navigate references, try ranked suggestions, preview a local change, recheck and undo it. |
| v0.44 | Incremental Lean server, tracing and profiler | Cancel obsolete work, recover after an edit or restart, compare the live state with a clean build and locate a slow proof step. |

For each operation save a replayable before and after state, including
ordered goals, local declarations, assignments shared between subgoals,
source ranges, actions, errors and work consumed. Compare mathematical
effects after matching branch identities. Allow different valid proof
terms for a new proof. Preserve the original evidence on a round trip.
An exhausted search leaves an open goal. A suggestion only becomes a
verified result after acceptance, complete replay and audit.

Extension support includes author-defined mathematical syntax, elaboration,
goal transformations, proof search and interactive explanations. Test
hygiene, scope, deterministic replay, rollback and useful errors in a
second library. Arbitrary host I/O and compatibility with the internals
of every Lean plugin are outside the mathematical comparison. If a plugin
provides a required mathematical operation, demonstrate that operation in
Lath or record a gap.

## Mathematical articles

Each row needs a new definition, a multi-step proof, a downstream use
and a failed variant whose cause is explained. Use the indicated public
projects to build capability. Use fresh projects of comparable depth for
the final comparison.

| Task | Article and reuse | Change the author must handle |
| --- | --- | --- |
| AB01 | Build a choice function from witnesses, derive a Galois connection and factor a homomorphism through a quotient. | Identify the classical dependency or missing compatibility law. |
| AB02 | Double count a finite relation, prove a divisibility lemma by strong induction and derive rank-nullity in finite dimension. | Change bases and account for a missing dimension assumption. |
| AN01 | Compare filter and metric limits, prove continuity of a bounded linear map and specialize a complex power series to the reals. | Explain why convergence in an open disk leaves boundary values undecided. |
| AN02 | Apply dominated convergence, then derive an expectation identity using independence. | Distinguish almost-everywhere and pointwise claims and supply a missing integrable bound. |
| CT01 | Construct the free category of paths and its universal functor, prove naturality and compare two categorical products. | Repair a reversed morphism or an invalid universe instantiation. |
| CT02 | Change coordinates in an affine construction and induce a map on homology from a chain map. | Detect a dimension mismatch or failure to preserve boundaries. |

These six groups give a minimum range of projects. Extend the inventory
to cover every remaining mathematical area present on the pin, including
specialized libraries such as algebraic geometry. Reuse earlier statements
and definitions only when they are available to both systems.

## Acceptance criteria

These proposed thresholds make the objective testable. Establish the
comparison inputs, per-case time and memory limits, machine configuration,
allowed dependencies and scoring method before a scored run. Pilot the
protocol on public examples. Keep development examples and their variants
out of fresh comparisons. Preserve the existing v1 evaluation split.
Record every attempted case, including failures and timeouts. A missing
input or invalid baseline requires a new valid comparison for that case.

### v0.48 · Formal expressiveness and native authorship

**PA01 — formal coverage.** Require the structural result from KT01 and
KT02, plus complete, independently reconciled replay of the mathematical
inventory. For every module report expected, reconstructed, kernel-checked,
matched and audited counts. Each must equal the full denominator. Require
zero unexpected axioms, unclassified entries, changed statements, silent
losses or accepted negative controls. A serialized Lean object, opaque text
escape or reference to the original declaration cannot discharge the task.

**PA02 — native authoring.** Cover every required mathematical operation
and at least three fresh projects per article group, including one
multi-file change in each group. Obtain independent Lean statements and
checked reference solutions. Give authors the same definitions, imports
and admissible lemmas, withholding solutions, equivalent aliases and
dependents that expose the answer. Require a full native solution for
every project, with the original hypotheses, no extra assumptions and a
checked downstream use. Reject the altered control in each project.

Editable mathematical terms, explicit intermediate steps and checked
automation are valid. Embedded `by Lean`, a pasted kernel encoding,
generated reconstructions of the reference proof and hidden external
solutions earn no native credit. Report each route separately. Replaying
a library demonstrates coverage of its declarations. It cannot measure
whether someone can create a new proof.

### v0.49 · Interactive assistance

**UX01 — matched operations.** For each inventoried operation include a
positive case, a recoverable failure and a changed-context case. Compare
the same starting tasks under equal elapsed-time and memory limits. Include
both small files and large mixed projects.

- Every required operation must work. For paired automated searches
  solve every case Lean solves under the budget, with checked evidence.
  Report additional successes separately. For retrieval and fixes, match
  or exceed Lean's first-result and first-five success rates per action
  and field. Score only applicable suggestions that survive replay.
- Require correct obligations and diagnostics after every scripted edit,
  zero stale or false successes and identical final audited results between
  incremental and serial Lath runs over at least 1,000 edits. Exercise
  cancellation, rollback, undo, restarts and concurrent document revisions.
- Measure at least 100 paired observations per operation, project size and
  cache condition on the same hardware, alternating order. Measure from
  request or edit to usable result. Report median and p95 latency,
  peak resident memory and timeouts. Target p95 at most 1.10 times Lean
  plus 50 ms for interactive actions, and at most 1.10 times Lean for
  clean builds. Target peak memory at most 1.25 times Lean. Include the
  full local process tree and report final verification separately.

**UX02 — proof writing and repair.** Use a counterbalanced crossover
study with mathematicians. Compare experienced Lean users and newcomers
to proof assistants separately. Give both tools equivalent onboarding.
Rotate fresh matched problems and tool order so nobody solves the same
problem twice. Test finding a result, constructing a proof and repairing
an upstream change. Record checked completion, elapsed time, help requests,
abandonments and actionable feedback.

Size each group from a pilot for at least 90% power at the margins below.
Freeze the sample size and analysis before collecting comparison data.
Use simultaneous one-sided 95% confidence bounds with participants and
matched problems as clusters. In each group and task class require the
lower bound on Lath minus Lean completion to be at least −5 percentage
points, the upper bound on the ratio of mean times to be at most 1.10
and the upper bound on extra help requests to be at most 0.25 per task.
Charge unfinished tasks the full time limit. Report raw counts and
uncertainty. An inconclusive comparison remains open. These practical
margins apply to usability only. Proof correctness has zero tolerance.

### v0.50 · Reproduction and upgrades

**EQ01** joins PA01, PA02 and UX02 on the same source revision, binaries,
library hashes and reference. Replay the OpenAI (OA10) and Anthropic
(RP10) regression sets on their respective pins. Keep both out of the
fresh scores. Reproduce machine checks in two clean roots
and recompute the human results from anonymized observations. Publish the
versioned inventory, per-field and per-action denominators, failures,
resource measurements and replay commands. A failing case reopens its
owning task and affected descendants. Retain the smallest counterexample
as a regression and use fresh problems after tuning.

**EQ02** repeats the comparison on the latest stable Lean version with a
compatible stable Mathlib release at assessment time. Record any lag
behind upstream. Diff inventories before scoring, account for added and
removed operations, and replay the original pin for regressions. Report
exact versions and dates. A newer untested pair has no current verdict.

Claim parity only for a pair that meets **all three** comparisons. Report
partial results by capability and the remaining gaps. The structural
argument concerns the specified mathematical representation. Finite
experiments measure actual library coverage and assistance on the named
workloads. They cannot establish identical behavior for all future
mathematics, users or extensions.
