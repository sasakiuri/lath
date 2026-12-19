# Language contract for Lath v1.0.0

The [master roadmap](../../ROADMAP.md) schedules the work. The [release criteria](../release/v1.0.0.md) govern acceptance. The [normative manuscript language](language.md), [grammar and production pairs](grammar.toml) and [frozen catalog](catalog.md) define the target fragment. The [toolchain contract](toolchain.md) specifies how tools share it. Implementation and release verification are separate milestones.

Run `python3 -m unittest -v tests.test_specification` for the public syntax, signature, alias, capture and reference controls. The [grammar interpreter](../../tools/specification.py) exercises the shared specification on public fixtures. Its successful parse supplies no evidence of theorem validity. The [semantic variations](judgments.toml) deliberately retain valid syntax so later checking suites must reject the intended mathematical change.

## Installed command and historical reference

Use the [public reference](../release/contracts.md) for the installed Rust
command, client contracts, migration, supported fragment and current limits.

At `8e7b9c5`, the [grammar and semantics](../spec.md#3-grammar-and-semantics) describe the Python reference. The [naming guide](../naming.md) defines preferred wording, inference conditions and legacy spellings. Use those two documents when replaying the Python baseline.

That historical fragment includes unary real definitions, arithmetic over reals and naturals, restricted quantification, equality and order chains, a weak inequality split and natural induction. The [Lean importer](../spec.md#4-scope-of-conversion-and-verification) accepts selected proof layouts under one import. The [mathematical IR](../mir.md) is a read-only export. The [agent protocol](../protocol.md) processes documents in memory. The early Rust preview covered a subset of source operations. The v1 targets for first-order proofs, packages and paper generation extend this reference.

## P0 language requirements

### A manuscript on paper

> Let A and B be sets of real numbers with A contained in B. Suppose every element of B has positive image under a function f from the reals to the reals. Choose any x in A. Then x belongs to B by inclusion, so f(x) is positive.

The fixed context has `A, B : Set ℝ`, `f : ℝ → ℝ`, `A ⊆ B` and `∀ t : ℝ, t ∈ B → 0 < f(t)`. The target is `∀ x : ℝ, x ∈ A → 0 < f(x)`. A reader must be able to inspect the intermediate obligation `x ∈ B`, its two premises `x ∈ A` and `A ⊆ B`, the substitution of `x` for `t` and the exact proof. Reversing inclusion leaves that obligation open unless other evidence supplies it.

### Syntax, typing and scope

- Use UTF-8, standard mathematical symbols and clear mathematical names. Extend the existing grammar with explicit precedence, associativity, block delimiters, binding positions, permitted omissions and a canonical spelling for each new form. Record examples and rejection cases before accepting a new spelling.
- Support classical first-order reasoning with typed equality, falsity, negation, conjunction, disjunction, implication, equivalence and ordered universal and existential quantifiers. Quantify over elements of declared domains. Named sets, functions and predicates have fixed signatures. General higher-order quantification falls outside this minimum.
- Include `ℕ` and `ℝ`, typed sets of elements with membership, inclusion, union and intersection, and total functions between named domains. Support application, composition and nonrecursive definitions of terms, predicates and sets. Check domain, arity, result type and body. Set inclusion means elementwise implication. Function composition requires matching intermediate types.
- Preserve the existing type binder `x ∈ ℝ`. In a proposition, `x ∈ A` requires a set whose element type matches `x`. Express a bounded universal as `∀ x : ℝ, x ∈ A → P(x)` and a bounded existential as `∃ x : ℝ, x ∈ A ∧ P(x)`. The type annotation alone supplies no membership proof.
- Resolve arithmetic, order and coercions through a versioned catalog of named, prevalidated structures and Lean instances. Record expected and inferred types, selected instances, implicit arguments and casts. Reject unresolved ambiguity with candidates and the annotation needed to distinguish them. A natural-to-real embedding must preserve its direction and operand.
- Bind names by scope and identity. A quantifier binds its body. A local hypothesis, witness or intermediate result becomes available only in the corresponding proof block. Substitution must avoid capture. Reject ambiguous imports, accidental shadowing, circular dependencies and references that escape a branch.

### Claims and trust

| Form | Meaning and required evidence |
| --- | --- |
| Definition | A typed name and body. Check both against the frozen original, including referenced definitions. |
| Lemma or theorem | A proposition with a proof. Both require the same kernel check and transitive audit. |
| Local assumption | A premise of the statement or an explicitly discharged subproof. Show its scope and how the proof discharges it. |
| Conjecture | An explicitly unproved claim. Preserve it for discussion and exclude it from usable proof evidence. |
| Explicit axiom | A named extra premise. Require explicit policy approval before conditional use. List the premise and every dependency on it. |
| Named hole | An obligation with its expected type and local context. Keep it inspectable and propagate incompleteness to callers. |

The default foundation permits only `propext`, `Classical.choice` and `Quot.sound`. Report actual use per declaration. An exceptional user axiom remains visible even when authorized. A dependent result is conditional, and a manuscript containing such an axiom cannot receive an unconditional verified verdict. An independent theorem may retain its own audit. Never convert a conjecture, `sorry`, `admit`, missing import or unfinished dependency into an axiom.

### Declarative proof rules

- Introduce and discharge hypotheses explicitly. Prove both parts of a conjunction, select a side for a disjunction and prove both directions of an equivalence. A proved conjunction gives either conjunct. Apply implications only with evidence of the antecedent. Prove negation by deriving falsity under the proposition being negated. Allow local intermediate claims with their own reasons.
- To prove a universal, take a fresh arbitrary element. To use it, supply a well-typed argument. To prove an existential, supply an in-scope witness and prove the substituted body. To use an existential, introduce a fresh local witness and its property. The witness cannot escape into the outer conclusion.
- Split cases using evidence that the alternatives are exhaustive. Require each branch to prove the same outer goal. For natural induction check the base and the successor step under exactly the appropriate induction hypothesis. For contradiction temporarily assume the negated goal, derive falsity, discharge the assumption and record the classical principle used.
- Retain the [calculation and method rules](../naming.md#method-catalog). Every inferred link must have a reconstructible proof. Expose any side conditions of unfolding or transforming an expression. Search by mathematical goal and context, with deterministic limits. Allow explicit local references and supported `by Lean` applications when completion fails.

## P0 conversion and evidence

Freeze the original ordered declarations, assumptions, domains, conclusions, definitions and dependency environment before proof search or repair. Link source revisions and ranges to scoped mathematical nodes, generated Lean declarations, the applied theorems and their premises. The [semantic preservation design](../adr/0002-semantic-preservation.md) governs independent comparison with elaborated types and bodies.

| Lean import outcome | Required behavior |
| --- | --- |
| Natural Lath | Reconstruct the inference using its typed context and original evidence. |
| Structured low-level form | Preserve explicit applications, arguments, scopes and dependencies for inspection and replay. |
| Opaque fallback | Retain exact source, location, environment identity and reason for fallback. Mark any dependence on retained source. Preservation alone supplies no proof. |
| Unsupported | Identify the offending range and stop conversion without deleting or replacing the construct. |

Check both endpoints in both directions against the same pinned environment. Require Lean kernel acceptance, independent agreement with the original claim and definition bodies, no open obligations and complete per-declaration axiom evidence. Record proof structure, natural wording, comments and byte preservation separately. Distinguish conversion failure, proof rejection, unsuccessful search, unavailable verification and a checked refutation. Missing evidence, timeouts and stale dependencies cannot certify a proof.

## P0 working with a research manuscript

- **Modules and packages.** Give declarations qualified identities, explicit imports and exports, and public or private visibility. Resolve a multi-file project with a versioned manifest and lockfile pinning source digests, Lean and Mathlib. Rebuild offline after provisioning. Reject cycles, private references from other modules and unresolved version conflicts. Local packages suffice without a registry.
- **Formatting and prose.** Preserve Unicode, comments and the order of mathematical text. Formatting twice must yield the same bytes. Separate explanatory prose from checked claims. Support title, authors, abstract, sections, subsections, displayed equations, references to results and equations, citations and a bibliography. Generate LaTeX from the same declarations and proof structure. Label hypotheses, conjectures, conditional results, incomplete proofs and verified theorems distinctly. Report broken references.
- **Tools.** Run [mathematical tests](testing.md) without giving finite samples proof status. Expose [formatting](formatting.md), checking, conversion, inspection, search and trial edits through the CLI and documented machine-readable interfaces. Include a basic [language server](lsp.md) with highlighting, diagnostics and local goal inspection. A repair must target one revision, preserve unrelated bytes and report changes in claims, obligations and axioms. Incremental verification must agree with clean verification. Ordinary operation must work without a model.

## Illustrative acceptance fixtures

Use the [public pairs](judgments.toml) and the checks below. Independently authored Lean statements and evidence of full verification are required separately.

| Goal or operation | Positive control | Negative control |
| --- | --- | --- |
| Inclusion example above | Derive membership in B and instantiate the bound. | Replace `A ⊆ B` by `B ⊆ A`. Reject the changed claim during repair. |
| `∀ x : ℝ, ∃ y : ℝ, x < y` | Choose `x + 1` after introducing `x`. | Reverse the quantifiers and reject the premature use of `x`. |
| `P ∨ Q, P → R, Q → R ⊢ R` | Apply the corresponding implication in each case. | Leave one branch open or cite its local hypothesis in the other branch. |
| `¬¬P → P` | Derive falsity from the temporary assumption `¬P` and the premise. | Omit the premise and leave the contradiction unproved. |
| `∀ n : ℕ, n ≤ n + 1` | Use the [checked induction pattern](../../examples/step_bound.lath). | Cite the induction hypothesis directly for the successor goal. |
| Cross-file definition | Import a public function and compare its body after a round trip. | Change its body while retaining its type. Invalidate dependent checks and reject the mismatch. |

## Beyond the minimum

P1 covers user-defined mathematical structures, extensible instance resolution and richer binders. Each extension needs scope, ambiguity, lowering and preservation rules before inclusion. The [project contract](project.md) defines shared defaults and lock requirements. P02 fixes the byte-level lock format. The [release criteria](../release/v1.0.0.md) require documenting the final supported subset and every known limit.
