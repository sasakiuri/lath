# Recovering mathematical proof steps

A mathematical reading names the inference an author used. In the Linux
Rust preview, [the reading service](../../crates/lath/src/conversion/natural.rs)
checks each proposed reading against the elaborated proof of the original
claim. A proof of the same claim can use a different premise or perform a
different calculation. Either difference matters.

## Choosing a premise

Consider these two admissible Lean declarations, checked separately
under `import Mathlib.Data.Real.Basic`.

```lean
theorem reverseEq (a b : ℕ) (h k : a = b) : b = a := Eq.symm h
```

```lean
theorem reverseEq (a b : ℕ) (h k : a = b) : b = a := Eq.symm k
```

The first has the following reading.

```text
theorem reverseEq
  let a, b : ℕ
  assume h : a = b
  assume k : a = b
  show b = a
proof
  by symmetry
end
```

The method takes the first usable equality in scope. For the second proof
the reader writes `by reversing equality k`. Its proof argument is the
innermost bound variable (index 0 for `k`). Replacing this step with
`by symmetry` or `by reversing equality h` uses index 1 instead. Both
prove the same goal. The comparison rejects either substitution. No
substitute is tried for a candidate supplied by the caller.

The reader matches the proof operand at the final argument of the
`Eq.symm` application. It uses the named form for a later equality
premise, a local equality or a real scalar equality. The short form
remains available for the first equality premise on natural numbers.
The selected binder must be in scope and the proof must reconstruct
the same checked term. For example, the second proof in
[NamedPremises.lean](../milestones/NamedPremises.lean) reads

```text
  have rev : b = a by reversing equality k
  by rev
```

The [third proof](../milestones/NamedPremises.lath) first saves `k`
as `saved`. There the operand must be `saved` even though using `k`
directly proves the same equality. Nested applications such as
`Eq.symm (Eq.symm k)` retain both applications under `by Lean`.

## Library interface

Use a fresh [pinned worker](../rust-worker.md) and a nonempty unit
identity. The following functions in
`lath_preview::conversion::natural` return version 1 conversion records.

| Function | Checked input |
| --- | --- |
| `from_lean(&mut worker, source, unit, budget)` | The entire imported Lean manuscript before recovering Lath |
| `compare(&mut worker, source, unit, candidate_lath, budget)` | The imported Lean manuscript and exactly the caller's proposed Lath text |
| `from_lath(&mut worker, source, unit, budget)` | The Lath manuscript, checked Lean export, reverse import and recovered Lath manuscript |

Pass the [derivation budget](derivations.md) as a `u16`, normally 512.
Bounded inference can exhaust its work allowance. A fully explicit step
can require zero search work. A failed automatic reading can earn
structured credit only after a separate successful check of the explicit
evidence against the same original. An unavailable checker cannot grant
credit through fallback.

The [explicit conversion contract](conversion.md) still applies, including
its archive, diagnostic locations and fidelity fields. A whole document
earns credit only with `status = converted`, `converted = true` and
`verified = true`. Read `class` with those fields.

| Class | Interpretation |
| --- | --- |
| `natural` | The checked result uses mathematical steps without explicit Lean reasons or direct library references. Definitions can be natural without any proof step. |
| `structured` | The checked result retains at least one explicit application or library reference. A mixed proof is structured. |
| `opaque` | The service has retained the original, for example when the manuscript has a private item, a title or an unrepresentable proof. No conversion credit. |
| `unsupported` | No successful representation is available. Inspect the status and diagnostics for unsupported syntax, rejection, an incomplete proof, disagreement or an unavailable checker. |

Use `conversion::recover(&report)` to recover archived source bytes,
including comments, line endings and spacing. An archive contains no
capability to execute or verify saved evidence.

## Inspecting a reading

1. Check the [import](lean-import.md) and `lowLevel` record. Source order,
   typed claims, definition and proof bodies, binder indices, applications,
   instance positions, auxiliary proofs and dependency inventories must
   be available. Unsupported syntax stops before submission. Rejection by
   Lean, a failed declaration audit and a missing session remain distinct.
2. For an inspected proof, `reading.version` is 1. The record gives the
   requested `budget` and ordered `declarations`. Each row names a checked
   declaration, its kind and its Lean byte span. Follow a `path` beginning
   at the declaration's `bodyExpr` root through the named Core edges.
   A `node` is a zero-based index in that graph. Application rows identify
   the head, function, argument and binder information. Binding rows give
   the Core name, source name, domain and premise role. The `domainHead`
   field gives the constant at the head of the domain, such as `Not`,
   or null if no constant heads the domain. Each use resolves a de Bruijn
   index to the binder in scope at that occurrence. The `premises` subset
   identifies uses of the declaration's named hypotheses. Each declaration's
   `branchNames` lists proof assumptions introduced by case analysis or
   induction. A binder for a typed local fact has a `fact` record. It
   identifies the zero-based layout `step`, the Lean instruction's byte
   `span` and the `valuePath` to its evidence. For a nested proof the
   span covers the heading and each link has separate provenance.
   Lean's `letFun` may give the same name to a parameter of the motive
   and the bound proof in the continuation. Only the continuation binds
   the fact for later steps. A local proof use records `factStep` on the
   actual bound variable. A decision's `locals` includes those uses and
   uses of branch assumptions under its selected occurrence. For a
   directed substitution it also
   records the cited local equality. Its binder must enclose the selected
   application and its use must resolve to that binder. Hypotheses of
   the theorem remain in `premises`. A case split reserves the application
   used to select the case,
   so two branches citing the same hypothesis must have separate evidence
   paths within their respective branches. Expanding a shared node into its
   distinct occurrences costs 96 units per occurrence plus its path length
   and any bound variable index. Each declaration may consume up to
   32 × 1024 × 1024 units, with at most 64 × 1024 × 1024 across the
   manuscript. Missing or oversized evidence prevents a reading.
   The [service frame limit](service.md) applies separately to the serialized reply.
3. Inspect `reading.decisions` for automatically rendered reasons. Each
   decision links a declaration and zero-based layout step to its source
   form and byte range. It records the original reason, candidate phrase,
   a supporting Core path when found, the selected premises beneath that
   occurrence, the proposed class and any fallback cause.
   The path is a location in the checked evidence. Several occurrences
   can share a head. Full replay determines whether the wording is faithful.
   Explicit caller candidates have no automatic decisions.
4. A tactic `by rfl` can elaborate to `Eq.refl`. The term `rfl` can
   retain the distinct head `rfl`. The former may require
   `by Lean Eq.refl _` while the latter admits `by reflexivity`. Likewise,
   `Eq.symm (Eq.symm h)` must keep both applications. A missing method,
   missing application or nested symmetry can preserve a structured reason
   directly. If a proposed replacement fails, inspect `reading.fallback`
   and `reading.failure`. When checked Core identifies differing declarations,
   those declarations revert to explicit steps. Others may keep the proposed
   readings if their checked terms agree. When attribution is unavailable
   the entire explicit rendering is used. One retry checks the complete
   manuscript. The candidate text alone never certifies a step.
5. Follow the [completion evidence](completion.md) in `replay` to the
   checked declaration and the inference trace, including its actual input
   order and local source identities. Every credited replay requires the
   independent [target check](correspondence.md), two matching fresh
   kernel checks and the [dependency and axiom audit](audit.md).
   Compare the complete result with the imported Core, including types,
   bodies, auxiliary declarations, selected instances and closure. Bound
   names and DAG sharing can vary. Premise identity, operand order,
   coercions and axioms must agree.

## Reading a checked export

For Lath input, `original` checks the manuscript and `lean` preserves the
actual emitted code. The safe importer can sometimes take that code
directly. Otherwise the service can prepare a second spelling from the
freshly checked export and its resolved declarations. For example it can
move explicit parameters from a quantified header into declaration
binders, expose a scalar argument of a definition, write a set
comprehension or remove a root qualification when the resulting name
cannot be shadowed. This operation is private to generated code. User Lean
input always passes the original complete preflight.

When present, `presentation.code` and `presentation.revision` identify the
second spelling. Its declaration origins record half-open byte ranges
in the original Lath (`source`), the actual Lean export (`standalone`)
and the proposed spelling (`generated`). In all cases `import.source`
is the text the importer checked. Lean layout ranges address that text.
A reverse import failure can report a generated position and the
corresponding Lath source range. Import must succeed under the same
permission rules, then match the first checked export before the service
can recover a reading. The final reconstruction must also pass full
replay. A presentation alone confers no credit.

## Public replay matrix

Run `python3 tools/qualify.py run T03` after provisioning. The
[Python inventory](../../tests/qualification_readings.py) requires the exact
set of successful Rust tests and labelled cases. The
[live checks](../../crates/lath/tests/readings.rs) follow paired graph
edges independently of the production comparator. They compare the
instance marks on every occurrence and recompute each reachable closure
and axiom inventory from the worker graph.

The [20 public import fixtures](../../crates/lath/tests/common/lean_inputs.rs)
each start with the handwritten Lean input. A second check begins with
the actual recovered Lath, follows the reverse import through to the new
checked proof and compares it directly to the initial Lean proof.
The expected classes agree in the two directions.

| Class | Fixture IDs | Reading |
| --- | --- | --- |
| Natural | `larger`, `step`, `successor` | Adding one, induction with the base bound and successor monotonicity, and a definition with a calculation |
| Natural | `split`, `strict`, `wrapped` | Written hypotheses, including a repeated use in different branches |
| Natural | `direct`, `refl`, `intro`, `function` | Transitivity with the original premise order or reflexivity |
| Natural | `predicate`, `cast`, `comprehension` | A predicate, the natural embedding and a set definition |
| Natural | `intersection`, `conjunction`, `tuple` | Projection or ordered conjunction introduction |
| Structured | `quoted`, `indented` | Explicit `Eq.refl` for the tactic proof |
| Structured | `calculation_terms` | A calculation using both `rfl` and `Eq.refl` |
| Structured | `nested_application` | Both nested symmetry applications |

The [42 method pairs](../../crates/lath/tests/common/readings.json)
come from the [catalog](catalog.md). The Python inventory checks both
source strings against the original fixtures in
[`tests/spec_catalog.py`](../../tests/spec_catalog.py) and
[`tools/spec_catalog.py`](../../tools/spec_catalog.py).
Each Lean example has a separate admission check. To run the kernel
checks, group at most seven declarations per manuscript and change
only the global name `result` to a distinct `catalogN`. Check both
starting languages. Each declaration must yield the specified method,
the same typed proof and the same transitive inventory.

The five canonical examples under [examples](../../examples) are
checked in their exact source spelling against their Lean companions.
The [semantic examples](../../examples/semantic) exercise inferred
steps, the natural embedding, guided proof and algebraic normalization.
The methods manuscript also has a separately authored Lean version.
Both versions must replay and the proposed pair must agree. For a
single normalization link the recovery can ask the normalizer to emit
its own calculation with the original typed endpoints. Combining
consecutive links or dropping an intermediate equality is forbidden.
At budget zero the methods example must retain all four explicit reasons,
including the nested congruence application with its separate `rfl` operand.
In `by Lean congr ( congrArg Add.add sameInput ) ( rfl )`, the second
pair of parentheses marks `rfl` as a library application occupying one
argument position. A bare identifier there denotes a local argument.

The separate Lath inventory uses the
[explicit controls](../../crates/lath/tests/common/explicit_inputs.rs).
The constant, equality and five mathematical manuscripts
(`larger`, `split_bound`, `step_bound`, `strict_bound`, `successor`)
have natural readings. Their applicability depends on checking the exact
export and any alternate spelling. Additional expected outcomes follow.

| Status | Fixture IDs | Cause |
| --- | --- | --- |
| Retained | `logic`, `sets`, `witnesses`, `algebra`, `alternate_choice` | The reverse import exceeds the permitted grammar. Each record gives the generated location, source origin and import diagnostic. |
| Retained | `private`, `title`, `shadow` | Visibility would be lost, a heading has no standalone declaration, or removing a qualification could capture a library name. |
| Incomplete | `named_hole`, `sorry`, `admit`, `unfinished_dependency` | Open goal or dependence on one |
| Rejected | All 19 altered explicit controls | Each must report its own expected syntax, scope, typing, proof, policy or kernel error. |

A proposed proof can pass Lean and still fail comparison. The suite
changes a premise, chooses a different automatic proof, drops two
symmetry applications, changes a tactic to a term, changes an assumption,
edits a definition, moves a cast, reorders or omits declarations and
changes visibility. The guided
[witness proof](../../examples/semantic/larger.lath) uses
`lt_add_of_pos_right` and `zero_lt_one`. Its type agrees with the
[direct proof](../../examples/larger.lean) using `lt_add_one`. Their
checked bodies differ, so a proposed conversion between them must fail.

All 66 prohibited Lean inputs are checked individually between two
accepted requests with consecutive IDs. The suite distinguishes a bad
proof, an unexpected auxiliary declaration, opaque and mixed documents
and a closed worker. No such outcome counts as a successful reading.
Public examples provide regression coverage for this fragment. They do
not establish general Mathlib conversion coverage or independent release
qualification.

### Separate logic reference

The [N02 Lean reference](../../crates/lath/examples/derive/logic.lean)
is a fragment without its import. As supplied it is unsupported. With
the approved header the complete file still includes explicit lambda
proofs outside the import grammar. Neither request reaches the worker.
The [corresponding Lath file](../../crates/lath/examples/derive/logic.lath)
can be checked. Its generated Lean includes unsupported proofs, so
reverse conversion retains the complete document without credit.

To locate the boundary, the suite also takes each declaration separately,
providing the approved header to the Lean excerpt. These diagnostic
cases are excluded from the public 20-document and 42-method counts.

| Declaration | Lean excerpt | Lath excerpt |
| --- | --- | --- |
| `autoExchangeConjuncts`, `autoExchangeAlternatives`, `autoConcludeByCases` | Unsupported lambda proofs | Retained after reverse import fails |
| `autoContraposition`, `autoIntroduceDoubleNegation`, `autoEliminateDoubleNegation` | Unsupported lambda proofs | Retained after reverse import fails |
| `autoBothDirections` | Both projections refer to the same equivalence. Automatic reasoning must reconstruct that ordered pair. | Same checked proof |
| `autoContradiction` | The negation applies to the selected premise in `contradiction no yes`. | Same checked proof |
| `autoEliminateFalse` | Elimination uses `falsity impossible`. | Same checked proof |
