# Roadmap to v1.0.0

The proposed first stable release covers writing, inspecting, repairing and verifying proofs in the [documented fragment](spec.md). A reader should be able to explain why a step works from the manuscript and recover the exact evidence used to check it.

## Starting point

At `8c54210`, the Python reference handles real and natural arithmetic, unary real definitions, quantifiers and witnesses, equality and order chains, a restricted case split and natural induction. Local completion is bounded. Lean checks full manuscripts and the optional worker exposes elaborated evidence. The Rust preview handles tokens, expressions and isolated definitions. The [architecture plan](architecture.md#rollout-and-completion-criteria) tracks migration separately.

The following milestones describe proposed release criteria. The [pilot](evaluation.md) measured four short tasks per language. It recorded no initial failures and collected no human reader scores, so it cannot establish repair ability or readability.

## 1. Give each inference a mathematical name

Prefer mathematical clarity over syntactic brevity. Every keyword should communicate its mathematical meaning. Use the [naming guide](naming.md) to review the grammar, diagnostic suggestions, examples and generated manuscripts. Standard mathematical notation such as `∀`, `∃`, `≤`, `ℕ` and `ℝ` stays available.

- Cover `calculation`, the strict inequality, equality and successor cases, and `by automatic reasoning`. Document which branch hypotheses are available and what happens when search runs out of work.
- For reflexivity, symmetry, transitivity and congruence, give the supported relations, premises and conclusion. Test each with a valid proof and an invalid application. For example, transitivity requires matching middle terms and symmetry of equality cannot reverse a strict inequality.
- Audit every preferred spelling against a paper example. Each entry needs an unambiguous meaning, an explanation of any omitted arguments, and a diagnostic for an unmet condition. Keep Lean-specific shorthand in compatibility input, explicit backend references and technical evidence.

## 2. Migrate existing manuscripts without losing evidence

Publish a mapping from every retained alias to its preferred form. Keep existing manuscripts readable through v1.0.0. Explain any normalization in the release notes and provide a way to review changes before writing. A local repair may change only the selected step. Test stale revisions, Unicode, comments and line endings.

For each old and new spelling, compare the parsed statement, definition bodies, scoped premises, proof steps and open obligations. In Lean imports, check the applied theorem, proof term and context before printing a mathematical reason. When recovery fails, preserve the supported proof as an explicit `by Lean` reference. Reject unsupported syntax at its source location. Test an ambiguous inference, an explicit fallback and an unsupported command separately.

## 3. Verify the release candidate

| Check | Evidence to publish |
| --- | --- |
| Reproducibility | Run `make check-all` on a clean checkout with the documented toolchains. Record revision, platform, versions and pass, failure and skip counts. Require all release tests to pass. |
| Preservation | Exercise every paired fixture in both directions and recheck both endpoints with Lean. Require unchanged ordered claims, definition bodies, materialized proofs and axiom sets. Compare elaborated types and definition bodies with the worker. Report changes in comments, layout and spelling separately. |
| Rejection | Require zero verified negative controls. Include changed assumptions, altered definitions, reversed quantifiers, out-of-scope evidence, unfinished dependencies, disallowed axioms, incomplete audits and an unavailable backend. Distinguish open goals from failed checks and unavailable verification. |
| Tool compatibility | Replay [protocol](protocol.md) and [MIR](mir.md) fixtures. Version incompatible changes and document migration. Compare Python and Rust over their shared grammar before switching any caller. Lean retains responsibility for elaboration and kernel checking. |

## 4. Evaluate understanding

Use fresh problems alongside the published examples. Freeze the questions, scoring rubric and budgets before collecting answers. Report denominators and failures for each group separately.

- **Readers.** Counterbalance the order of the preferred and older spellings. Score correct identification of assumptions and domain, conclusion and quantifier order, and decisive inference or witness using the [reader rubric](evaluation.md#reader-study). Record misread terms.
- **Agents.** Ask agents to explain the same steps and repair a deliberately incorrect one. Compare with direct Lean under the [paired protocol](evaluation.md#protocol). Record explanation scores, first-pass successes, successful repairs per initial failure, verification calls, time and tokens. Report seeded errors separately from spontaneous failures.
- **Paper proofs.** Render representative chains, witness choices and branches as mathematical prose and notation. Compare each rendering with the checked manuscript for scope, relation strength, witness dependencies and reasons. Mark open goals and backend references visibly. Require zero silent changes of mathematical meaning and record reader scores separately from source scores.

Resolve any naming ambiguity that changes the perceived claim or inference, add a regression case and repeat the affected checks before freezing the vocabulary. Publish the supported subset, measured limitations, compatibility policy and reproduction commands with v1.0.0.

## Later proposals

Extensionality, general arithmetic decision procedures, rewriting, substitution and simplification each need a precise domain, direction or strategy, binding rules, generated obligations and a way to inspect the proof before becoming standard operations. Full Mathlib import, a complete Rust migration and formal proofs of translation correctness remain separate projects.
