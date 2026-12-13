# ADR 0002. Compare the original mathematics with checked declarations

**Proposed for v1.0.0.** This decision extends the [language boundaries](0001-language-boundaries.md). The [language contract](../specification/README.md) defines the supported forms. The [roadmap](../../ROADMAP.md) controls adoption.

## Problem

In [strict_bound](../../examples/strict_bound.lath), the hypotheses `a ≤ b` and `b < c` imply `a < c`. A faulty exporter could emit `a ≤ c` and supply a correct proof of that weaker result. Lean would accept the declaration. A reverse converter with the same mistake could even reproduce the original text. Lath needs independent evidence that the theorem proved was the theorem requested.

At `8e7b9c5`, [verify.py](../../lath/verify.py) compares ordered claims and definitions, reparses explicit proof output and checks additional Lean examples for theorem types and definition bodies. Worker round trips also compare elaborated signatures and definition bodies through `_core_signature`. The [worker](../../backends/lean/Main.lean) inspects the checked environment and collects transitive axioms. These checks share parts of the original parsing and lowering logic. The default one-shot path has no structured Core comparison. The design below requires stronger evidence for v1.

## Proposed decision

### Freeze an independent typed baseline

Capture the original revision, declarations, visibility, ordered binders, assumptions, conclusions, definition bodies and dependency environment before any attempt to complete or repair a proof. Preserve source locations and qualified identities. An edit to the mathematical task starts a new baseline under explicit author control. A trial proof repair cannot replace its own baseline.

For **Lath input**, build a small specification interpreter over the original lossless syntax. Give it its own binder stack and translation rules for the supported subset. Construct explicit Lean types and definition terms directly from those rules, using a reviewed mapping from mathematical operators to permitted typed constants. Resolve names and expected types against the locked environment. Check each definition in dependency order. For a claim, type-check the proposition without introducing an axiom or needing its proof. This permits comparison during a draft. Reject unresolved or ambiguous interpretations. The interpreter must never derive its expected expression from the production MIR, emitter, proof search or regenerated source.

For **Lean input**, extract the original types, definition values and proof evidence directly from a successful check of the supported source in an approved environment. Do this before attempting to recover natural language. Compare the interpreted Lath result and its regenerated Lean declarations with that frozen original. An opaque fallback can retain source and its provenance without asserting a checked translation. An unsupported construct must survive as an explicit diagnostic.

### Check the translation and the proof

1. Review each translation rule against the mathematical specification. Record its syntax, binding and typing conditions, implicit choices, result and rejection cases. For example, bounded universal quantification uses an implication while bounded existential quantification uses a conjunction. Require a separately written Lean example and an invalid or meaning-changing variant for each rule.
2. Elaborate the actual emitted source in a fresh state with the same locked imports and options. Require kernel acceptance for every completed declaration. Match the expected and returned declaration inventories exactly. Identify every compiler-generated auxiliary, its checked owner and its audit. Reject unexplained additions, omissions, duplicates and partial evidence.
3. Compare ordered declarations, scope identities, binder kinds, domains, premises, conclusions, universes and definition bodies. Compare resolved constants, instance choices, implicit arguments and coercion paths explicitly. Use scoped structural comparison independent of display names, source formatting and expression graph numbering. Preserve user-facing names and binder order separately during repairs. A changed assumption or definition is a mismatch even if the new theorem is also true.
4. Allow only documented equivalences. For a rule requiring definitional equality, check fully instantiated, well-scoped expressions in matching local contexts under a fixed transparency policy. Record the rule and comparison result. Never let unification fill an unknown part of the baseline. A propositional equivalence or identical printed type cannot override a structural mismatch.
5. For both conversion directions, check the original and regenerated endpoints, including the intermediate representation against the baseline. Replay the evidence behind reconstructed proof steps. Report the fidelity of proof structure, source text and comments separately. For repairs, the proof may change. Report which obligations, premises and axiom dependencies changed.
6. Require complete transitive dependency and axiom evidence for each declaration. Apply the [foundation policy](../specification/README.md#claims-and-trust) to the actual dependency closure. A user axiom requires explicit authorization and makes dependent results conditional. Block certification on any unapproved axiom, `sorryAx`, admission, conjecture used as evidence, unresolved obligation or unfinished dependency.

Return a source-linked explanation of the first difference, with expected and actual typed fragments. Record the two revisions, environments, translation rules, checked expressions, proof dependencies, axiom sets, diagnostics and comparison results in versioned evidence. A rejection, unavailable backend, timeout, incomplete comparison and unsuccessful search each need distinct explanations. None establishes falsity or authorizes a verified label.

### Trust, isolation and reuse

Treat Lean source, compiled imports, plugins and build scripts as potentially executable. Admit only approved dependencies with matching identities and content hashes. Resolve these from a controlled search path. Never invoke project-supplied build logic merely to inspect a file. Refuse unauthorized execution, preserve the source and explain the limitation. A pinned digest identifies content but cannot establish its safety.

Reuse only immutable approved imports across requests. Separate the specification and candidate environments so generated declarations cannot influence expected types. Give each request fresh namespace, options, local context and metavariable state. Bound input, output, time and memory. On cancellation or protocol failure discard late replies and restart a compromised session. A fresh Lean environment alone cannot contain arbitrary code.

Reuse complete evidence only from a trusted cache with matching source, transitive dependency and import digests, compiler, translator, adapter, protocol and toolchain versions, options, search budget and axiom policy. Include the baseline and candidate identities for a comparison. Track resolution contexts as well as used declarations. A newly visible instance can change an old lookup. On incomplete dependency information, corruption or an unknown schema, discard the entry and recheck from source. A cached success flag alone has no authority.

## How to challenge the decision

Extend the [live worker tests](../../tests/lean_worker.py) and [definition tests](../../tests/test_definitions.py). Generate well-scoped typed examples from each supported rule and compare both conversions against independently written reference cases. Check capture avoidance, substitution, stable binding under harmless renaming and deterministic replay. Retain seeds and minimized failures.

| Deliberate change | Required observation |
| --- | --- |
| Weaken the conclusion of `strict_bound` and adjust its proof so Lean accepts it. | The comparison reports the changed relation. |
| Strengthen a premise, swap quantifier order or capture an outer witness. | The comparison identifies the changed premise, binder or scope. |
| Keep the type but alter a definition body, cast direction or selected instance. | The typed comparison fails at the changed expression. |
| Change both production printers consistently while keeping the baseline fixed. | The independent checker detects the wrong meaning even if the text returns unchanged. |
| Remove an axiom entry, hide an admission in a dependency or truncate an endpoint reply. | The audit withholds certification. |
| Replace an import, change policy, cancel a request or reuse a declaration name in another project. | Stale evidence is discarded. A clean run and a completed incremental run agree. |

Require each deliberately altered case to fail for its intended reason. Include valid controls to expose a checker that rejects everything. A surviving semantic mutation blocks the affected rule pending review.

## Precedents and limits

- Lean 4.19.0 [`collectAxioms`](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean#L21-L45) traverses the checked environment and skips missing names. This motivates a separate completeness check. Pinned Mathlib [`assert_no_sorry`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Util/AssertNoSorry.lean#L19-L24) tests for `sorryAx` in this result. Lath must also account for all other axioms.
- Lean 4.19.0 [`isDefEq`](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Basic.lean#L2168-L2181) can assign metavariables. This motivates the closed comparison inputs and separation of comparison from proof search.
- Lean 4.19.0 [`importModules`](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Environment.lean#L1876-L1899) documents interpreter use when loading environment extensions and the plugin loading path. Kernel checking of new declarations does not independently validate imported binaries.

The additional interpreter costs engineering effort and another elaboration pass. Conservative comparison can reject legitimate formulations. Differential testing against Python helps migration but shares the current fragment's assumptions. Shared syntax, the reviewed interpretation, the checker, the locked Lean environment and the evidence transport remain trusted. Independent fixtures and mutation tests reduce the risk of a common mistake. They provide neither a formal proof of compiler correctness nor a guarantee that prose captures the author's intent.

## Related research

- Markus Wenzel, [Isar — A Generic Interpretative Approach to Readable Formal Proof Documents](https://doi.org/10.1007/3-540-48256-3_12) (1999). The structured proof document is a precedent for keeping the reader's local argument and proof context available. Lath should retain the intermediate calculation and its premise links even when the final proof term nests those steps.
- Leonardo de Moura and Sebastian Ullrich, [The Lean 4 Theorem Prover and Programming Language](https://doi.org/10.1007/978-3-030-79876-5_37) (2021). Lean's extensible front end and checking architecture inform the boundary between the Rust host and Lean elaboration. This motivates using version-pinned elaboration evidence and auditing which extensions and imports run.
- [Language Server Protocol 3.17](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/) provides the interoperability target for document versions, position encoding, diagnostics and cancellation. A client request ID alone cannot establish which manuscript a response describes.
