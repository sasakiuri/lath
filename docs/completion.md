# Proof completion by mathematical content

A mathematician can specify a relation, supply an intermediate fact, or give the exact proof. The checker always keeps the theorem statement fixed. The automatic path uses the same Lean verifier and axiom audit as explicit proofs.

## A proof on paper

> Given a real x, take y = x + 1. Since 1 is positive, x < x + 1, hence x < y.

The [guided source](../examples/semantic/larger.lath) follows this argument.

```text
theorem larger
  show ∀ x ∈ ℝ, ∃ y ∈ ℝ, x < y
proof
  take x
  choose y = x + 1
  since 0 < 1
    x < x + 1
  therefore x < y
end
```

After substitution, the middle line and conclusion both denote `x < x + 1`. The first line constrains which rule can close this goal. Its premise must be proved in the existing context. The output contains no additional assumption about 1.

```lean
theorem larger : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  refine ⟨x + 1, ?_⟩
  calc
    x < x + 1 := lt_add_of_pos_right x zero_lt_one
```

Without the hint, the [shorter version](../examples/semantic/clearly.lath) uses `clearly x < y` and reconstructs `lt_add_one x`. Both versions leave Lean responsible for type inference and proof checking. A one-line `therefore` or `obviously` has the same semantics as `clearly`.

In a `calculation`, choose how much of the argument to specify at each step.

| Lath step | Constraint |
| --- | --- |
| `x < x + 1  by automatic reasoning` | Search all supported methods within the work budget. |
| `x < x + 1  by adding one` | Use the fact that adding one strictly increases the value. |
| `x < x + 1  by adding a positive quantity` | Prove positivity of the added quantity and use it to justify the increase. |
| `x < x + 1  by Lean lt_add_one x` | Check the specified application with that exact argument. |

The [named methods](naming.md) constrain the final inference. Their premises can still require automatic reasoning. For example, the [last step of this proof](../examples/semantic/methods.lath) uses `by transitivity` to combine a weak bound with a strict one. If the only available fact directly states the goal, transitivity still needs an intermediate point.

## Diagnosing a missing premise

Suppose one wants to show that adding a real y increases x. Save the following as `increase.lath`.

```text
theorem increase
  let x, y ∈ ℝ
  show x < x + y
proof
  clearly x < x + y
end
```

```sh
python3 -m lath search increase.lath increase s1
python3 -m lath verify increase.lath
```

The candidate `lt_add_of_pos_right x ?p1` needs `0 < y`. Search reports the missing relation in `remaining`, and verification produces `proof.unresolved`. The example has the counterexample x = y = 0. Search itself made no judgment about falsity. Adding a premise would change the task. An author can state a separate theorem with that premise and use `verify --against increase.lath` to see the change.

The [positive product example](../examples/semantic/reasoning.lath) starts with two positive factors. Search first derives positivity of their product, then uses it to prove a strict bound. Replacing `since 0 < u * v` with an unrelated fact fails even when the conclusion is provable by another route.

## Search and limits

1. Parse expressions with precedence and grouping. Check names, quantifier order, types and branch scope. Substitute witnesses and unfold previous, nonrecursive real definitions in declaration order. Record the written endpoints when they differ from the resulting goal.
2. Match both endpoints of a rule against the expression trees. Repeated parameters must bind to identical terms. Look for evidence in local assumptions, induction hypotheses and earlier locally complete declarations of the same domain. A previous theorem may have universal arguments after its hypotheses. An existential conclusion cannot be instantiated as a universally quantified rule.
3. Search the local comparison graph in breadth-first order. Equalities can be reversed, strict inequalities can be weakened, and composing a strict link with a weak link gives a strict bound. Never promote a weak inequality to a strict one.
4. Try the applicable [algebra and order schemas](../lath/algebra.py) in a fixed order. For instance, adding a positive quantity requires a proof of positivity. Recursively discharge its premises. The standard embedding of naturals into reals preserves and reflects equality and order. In [these examples](../examples/semantic/maps.lath) both complete endpoints have an explicit cast. Lean resolves the associated instances, including the characteristic-zero requirement.
5. For equality, also try symmetry, [normalization](../lath/normalize.py) and transport under addition, multiplication or squaring. Each rewrite constructs a proof, including the congruence and transitivity needed to combine rewrites. Normalization expands squares and products of sums, removes units and zeros, and sorts summands and factors. It can prove `(x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2`. General coefficient arithmetic, subtraction and arbitrary exponents are outside this fragment.

Search stops at the first successful stage. Multiple complete direct applications may be reported. Partial applications describe unmet premises when no full proof is found. An explicit `since` requires the written relation as an immediate premise of the chosen inference. The source order of assumptions and declarations matters for ties.

The default budget is **512 work units per automatic step**, including steps that name a method. `--budget N` accepts integers from 0 to 4096. Zero disables automatic proof construction. Checking an explicit supported term remains available, with a separate reconstruction bound of 4096 for nested applications. Work counts rule probes, fact matching, graph edges and proof-producing rewrites. It is a deterministic counter for this compiler version. Wall time also depends on expression sizes, the machine and Lean startup.

Recursive premise search and graph paths each have depth limit 8. Expressions are limited to depth 64, 511 nodes and 4096 characters. Normalization stops at 128 proof steps or 4096 proof characters. A work or recursive depth limit yields `proof.search_limit`. Other unsuccessful attempts, including failure within the path or normalization bounds, can yield `proof.unresolved`. Lean runs with automatic implicit declarations disabled and a 90 second timeout per invocation. A verifier outage leaves verification incomplete.

These rules cover a selected fragment of the pinned library. They do not enumerate all of Mathlib. Lath matches concrete real and natural structures and delegates full elaboration and definitional equality to Lean. Arbitrary user-defined type classes, mixed-domain arithmetic and general predicate logic are outside the current grammar. The checker may fail to reconstruct a valid argument. No LLM, external model service or random seed is involved.

## Reading and checking a trace

```sh
python3 -m lath inspect examples/semantic/larger.lath larger s1
python3 -m lath search examples/semantic/larger.lath larger s1 --budget 512
python3 -m lath verify examples/semantic/larger.lath --against examples/larger.lean
python3 -m lath verify examples/semantic/larger.lath --budget 0
```

The last command intentionally fails with an open obligation. The first two return step information directly. In a verification report, look under `declarations[i].steps[j]`.

| Field | What to inspect |
| --- | --- |
| `goal`, `writtenGoal`, `domain`, `variables` | The normalized local relation, its original spelling before unfolding when different, and the types in scope |
| `assumptions`, `witnesses`, `branch`, `since` | Facts in scope, the chosen values, and any branch or required premise |
| `method`, `completion.status`, `completion.failure`, `completion.work`, `completion.budget` | Selected method, search outcome, the reason search stopped and the work used |
| `completion.candidates` | Applications with bindings, evidence, premises and missing conditions. Candidates alone always have `verified: false` |
| `completion.inferences`, `completion.term` | Ordered derivation, mathematical rationale, and the explicit proof submitted to Lean |
| `obligations`, `diagnostics` | Outstanding steps and source locations, including branch and declaration context |
| `generatedLean`, `lean.expansions` | Emitted declarations and Lean's elaborated automatic proofs with implicit arguments and type-class instances visible |
| `lean.axioms`, `lean.unapproved`, `axiomDelta` | Per-declaration audit, policy violations and changes against a checked baseline |
| `statementPreserved`, `definitionsPreserved`, `lean.status`, `verified` | Independent structural comparison, execution result and final verdict |

The structured trace explains the local proof plan. The expanded Lean declaration includes elaboration of the surrounding calculation and quantifiers. An incomplete expansion fails the audit. For an explicit proof, request `verify FILE --expand NAME`. Use [revision-checked edits](../README.md#repair-a-single-step) to test or apply a candidate. A user or an agent can replace a one-line conclusion with a different conclusion or with a calculation link. Editing a guided block must preserve its premise and matching conclusion.

### Lean search on an elaborated declaration

After `make backend`, run the following query to search the type of a completed theorem.

```sh
python3 -m lath verify examples/strict_bound.lath --backend worker --lean-search strict_bound
```

The name selects the theorem in this manuscript. Lean tries a bounded library catalog against its target and local context. In this example `lean.search.strict_bound` reports the inferred proof `lt_of_le_of_lt hab hbc`, along with candidates that still need evidence. A result with `metaChecked: true` and `verified: false` passed a local type comparison. To certify a replacement, run a verified trial. Use the local `search` command for a goal in an incomplete manuscript. See the [protocol](protocol.md) for the evidence format and the [architecture](architecture.md#lean-adapter) for current coverage.

## Lean import and preservation

```sh
python3 -m lath from-lean examples/larger.lean
python3 -m lath from-lean examples/larger.lean --explicit
python3 -m lath roundtrip examples/larger.lean
```

The importer parses a typed declaration and the supported proof layout. The applied theorem suggests a mathematical method. The importer reconstructs a proof in the original goal and branch context and accepts that wording only if the exact term and arguments match. A single-premise algebraic application can suggest a `since` block. A composed equality can express several operations, so the importer also tries algebraic normalization with any remaining budget.

| Goal in context | Lean term | Reconstructed Lath reason |
| --- | --- | --- |
| `x + y = y + x` | `add_comm x y` | `by commutativity of addition` |
| `x * y * z = x * (y * z)` | `mul_assoc x y z` | `by associativity of multiplication` |
| `x < z` given `p : x < y` and `q : y < z` | `lt_trans p q` | `by transitivity` |
| `x < x + 1` | `lt_add_one x` | `by adding one` |
| `x ^ 2 = x * x` | `pow_two x` | `by definition of a square` |

The [larger example](../examples/larger.lath) imports with `by adding one`. Use `--explicit` to retain `by Lean lt_add_one x`. If two hypotheses have type `y = x` and reconstruction chooses the first while the original proof used the second, the importer keeps the choice explicit, for example `by Lean Eq.symm second`. An unrecognized reference that fits the term grammar can survive conversion this way. Verification still requires a supported application. Unsupported Lean constructs produce an input error. The importer does not execute arbitrary tactics.

Round trips compare ordered definitions, assumptions, binders, conclusions and proof steps after materializing the reasons. They check both endpoints with Lean and require equal axiom lists. A guided explanation may become a one-line conclusion if both communicate the same proof term. Spelling, comments and reconstructed proof structure have separate preservation flags. A successful round trip can have `textPreserved: false`.

## Evaluation

Run `python3 -m benchmarks.completion` or `make completion` from the repository root. The benchmark masks one reason at a time for lookup and edit tests, then masks every reason in a second copy and verifies the entire batch. For a stable baseline it uses [five explicit examples](../benchmarks/fixtures/explicit) archived at `8c54210` and five small algebra or order proofs. It retains the original `calc` and `by auto` spellings. The [paired pilot](evaluation.md) measures a different task.

The following table records the historical run at `4a15712`. Its character counts and timings apply to that run. Use `python3 -m benchmarks.vocabulary` to compare the archived manuscripts with their current mathematical wording and check local reconstruction against the paired Lean sources.

| Measurement | Explicit | Automatic |
| --- | ---: | ---: |
| Library lemma references | 9/16 (56.25%) | 0/16 |
| Local fact references | 6/16 | 0/16 |
| Reflexivity references | 1/16 | 0/16 |
| Characters in reasons | 138 | 64 |
| Total source characters | 1475 | 1401 |
| Median local time per source | 0.81 ms | 2.05 ms |

On revision `4a15712` with Linux, Python 3.12.14, Lean 4.19.0 and the pinned Mathlib, all 16 automatic steps were reconstructed in 356 work units. All 10 theorems passed Lean with the original definitions and assumptions. Per-declaration axiom lists were identical across all checked endpoints. The induction proof used no axioms. Each real theorem used `propext`, `Classical.choice` and `Quot.sound`. Lean import hid all nine library references. The explicit and automatic Lath round trips and the Lean round trip each preserved 10/10 materialized proofs. The automatic batch changed some source wording.

The first complete candidate matched the original reason in 16/16 individual queries. All 16 one-step substitutions preserved the surrounding text, goal and branch. Four controls stayed open as expected, covering a strict self-comparison, zero budget, absent positivity and a false `since` hint on an otherwise provable goal.

Timing is the median across sources of 11 warm parse-and-analyze runs per source. It excludes Lean. These examples exercise known rules and give no estimate of coverage on unseen mathematics. Reader comprehension and the time humans or AI agents need to repair proofs require a separate study. Replacing a familiar local name with `by automatic reasoning` can obscure the argument even when the result checks.
