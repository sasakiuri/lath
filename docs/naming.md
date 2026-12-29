# Naming mathematical inferences

Prefer mathematical clarity over syntactic brevity. Every keyword should communicate its mathematical meaning.

## Writing for a reader

Use the term a reader would use to explain the argument on paper. Write `by symmetry` when reversing an equality. Write `by commutativity of addition` when exchanging the summands. Those are different reasons even when they yield the same displayed equation. Name local facts for their role, for example `upperBound` or `positiveFactor`. Short mathematical variables such as `x` and `n` are idiomatic.

Keep familiar symbols such as `∀`, `∃`, `ℝ`, `ℕ`, `∈` and `≤`. The same principle applies to `∑` when sums with binders are added. The current [expression grammar](spec.md#3-grammar-and-semantics) has no such binder. In this fragment `x ∈ ℝ` in a binder declares the type of `x`. It introduces no extra hypothesis.

Give each new inference a single preferred name. Specify the domain, the direction, the required premises, the conclusion, which arguments are inferred and which failures leave a goal open. Supply a paper example, a checked example, a counterexample to a tempting misuse and a conversion test. Keep the same phrase in source, generated Lath, diagnostics and the `method` field of [machine-readable evidence](mir.md).

## Method catalog

A method follows `by` on a calculation line or on its own after any `take` and `choose` lines. The latter form uses the remaining target. In the [four-step example](../examples/semantic/methods.lath) the last line asks for `total < limit`. The local facts `total ≤ bound` and `bound < limit` supply the intermediate value and both premises of transitivity.

A method selects the final mathematical inference. The compiler infers operands from the relation, unfolds local definitions, substitutes chosen witnesses and searches for evidence in the current branch. The same bounded search can discharge premises. A direct assumption of the goal cannot stand in for the requested method. To leave the inference open, use `by automatic reasoning`. To choose a particular witness to a premise, cite the fact or supply the exact application with `by Lean`.

The tables list all 42 method phrases, without the introductory `by`. Examples use well-typed terms over one of `ℕ` and `ℝ` unless specified. The displayed direction matters. The compiler retains the proof of each inferred premise. Exhaustion and missing evidence are distinct [failure modes](completion.md). Every completed manuscript still needs Lean verification.

### Equality and order

| Method | Required evidence and result |
| --- | --- |
| `reflexivity` | After substitution and unfolding, the endpoints must coincide. Establish `a = a` or `a ≤ a`. Weak reflexivity currently needs an endpoint representable as an explicit argument without a cast. There is no strict case. |
| `symmetry` | For `a = b`, supply `b = a` from a local fact or a supported unconditional arithmetic identity. Inequalities have no such reversal. |
| `transitivity` | Compose comparisons with a shared middle term. For equality every link must be equality. For order, equalities may supply weak bounds. A strict link forces a strict result. A weak conclusion requires a chain with no strict link. Search can use up to eight assumption edges, including reversed equalities. |
| `congruence` | Both sides must apply the same operation, currently `+`, `*` or `^ 2`. Prove equality of corresponding arguments, including reflexivity for unchanged ones. This gives equality of the results. |
| `weakening a strict inequality` | Derive `a ≤ b` from `a < b`. |
| `weakening equality to an inequality` | Derive `a ≤ b` from `a = b`. |
| `algebraic normalization` | Reduce both sides of an equality to the same ordered sum of products. Expand squares, doubling and products over sums, apply unit and zero laws, reassociate and sort. Each transformation needs a derivation. The procedure is bounded and incomplete. |

### Arithmetic identities

| Method | Supported form |
| --- | --- |
| `commutativity of addition`, `commutativity of multiplication` | Exchange two operands of the named operation, as in `a + b = b + a`. |
| `associativity of addition`, `associativity of multiplication` | Regroup from left to right, as in `(a * b) * c = a * (b * c)`. |
| `exchanging the first two summands`, `exchanging the first two factors` | Exchange `a` and `b` in `a + (b + c)` or `a * (b * c)`, preserving the grouping. |
| `exchanging the last two summands`, `exchanging the last two factors` | Exchange `b` and `c` in `(a + b) + c` or `(a * b) * c`, preserving the grouping. |
| `doubling` | Either `2 * a = a + a` or `a * 2 = a + a`. |
| `definition of a square` | Expand `a ^ 2 = a * a`. |
| `left distributivity` | Expand `a * (b + c) = a * b + a * c`. |
| `right distributivity` | Expand `(a + b) * c = a * c + b * c`. |
| `additive identity`, `multiplicative identity` | Remove a summand `0` or a factor `1`, respectively, on either side of the operation. |
| `multiplication by zero` | A product with either factor `0` equals `0`. |

### Bounds and signs

| Method | Required evidence and result |
| --- | --- |
| `positivity of one`, `nonnegativity of one` | Establish `0 < 1` or `0 ≤ 1` in a determined domain. A purely numeric real premise inherits its domain from the application. |
| `adding one` | Establish `a < a + 1`. |
| `adding a positive quantity`, `adding a nonnegative quantity` | Given `0 < b` or `0 ≤ b`, compare `a` with `a + b` or `b + a` using `<` or `≤`, respectively. |
| `monotonicity of addition` | From `a ≤ b` and `c ≤ d` derive `a + c ≤ b + d`. |
| `strict monotonicity of addition` | Compare both pairs in the same direction. At least one strict comparison yields `a + c < b + d`. |
| `multiplication by a nonnegative quantity` | From `b ≤ c` and `0 ≤ a`, multiply both sides on the same side by `a` and preserve `≤`. |
| `multiplication by a positive quantity` | From `b < c` and `0 < a`, multiply both sides on the same side by `a` and preserve `<`. |
| `positivity of a sum`, `positivity of a product` | Both operands must be positive. The corresponding result is positive. |
| `nonnegativity of a sum`, `nonnegativity of a product` | Both operands must be nonnegative. The corresponding result is nonnegative. |
| `nonnegativity of squares` | Establish `0 ≤ a ^ 2` or `0 ≤ a * a` with no assumption on the sign of `a`. |

### Naturals and their embedding into the reals

| Method | Required evidence and result |
| --- | --- |
| `nonnegativity of natural numbers` | Establish `0 ≤ n` for a natural term `n`. |
| `monotonicity of the successor` | Given the local fact `m ≤ n` over naturals, derive `m + 1 ≤ n + 1`. |
| `order preservation under the natural embedding` | Lift `m < n` or `m ≤ n` to the corresponding comparison between their real images. |
| `order reflection under the natural embedding` | Recover the same comparison of naturals from a local comparison of their real images. |
| `equality preservation under the natural embedding` | Lift `m = n` to equality of their real images. |
| `injectivity of the natural embedding` | Recover `m = n` from a local equality of the two real images. |

The [embedding examples](../examples/semantic/maps.lath) show how to write the real images. The cast must cover each entire endpoint. The direction of the inference distinguishes preservation from reflection.

The Rust preview also has three [real inequality methods](specification/derivations.md#real-inequality-steps).
For `multiplication by a negative quantity` and `multiplication by a nonpositive quantity`,
compare the two unscaled terms in reverse order and prove the sign of the common
factor. For `multiplication of inequalities`, supply both comparisons and the
two signs needed for the intermediate product.

## Compatibility and reserved words

The [grammar](spec.md#3-grammar-and-semantics) recognizes declaration words (`define`, `theorem`, `lemma`), scope and goal words (`let`, `assume`, `show`), proof delimiters (`proof`, `end`), quantifier actions (`take`, `choose`) and structural words (`calculation`, `cases`, `case`, `induction`, `by`) in their grammatical positions. Use `case zero` for the base of natural induction. The other cases appear below. A `since` block requires its stated premise and a matching `therefore` conclusion. A single `clearly`, `obviously` or `therefore` requests the same checked completion. Prefer showing the inference when it is the key mathematical idea.

| Older input | Preferred wording | Meaning |
| --- | --- | --- |
| `calc` | `calculation` | Each line continues from the preceding right endpoint unless both endpoints are written. |
| `case lt h` | `case strict inequality h` | In the first branch of a split on `a ≤ b`, introduce `h` proving `a < b`. |
| `case eq h` | `case equality h` | In the second branch of that split, introduce `h` proving `a = b`. |
| `case succ k prior` | `case successor k prior` | To prove `P(k + 1)`, introduce `k` and the induction hypothesis `prior` proving `P(k)`. |
| `by auto` | `by automatic reasoning` | Search within the work and depth limits. A single automatic conclusion may print as `clearly`. |
| `by rfl`, `by Eq.symm h` and other supported raw applications | A reconstructed method, a visible premise or `by Lean` followed by the application | Keep the exact underlying evidence. |

An entire method phrase after `by` has priority over a reference. If a previous manuscript used `by symmetry` for a local fact named `symmetry`, write `by Lean symmetry` to preserve that reference. Prefer an informative name like `reversedBound` in new manuscripts. A variable named `square` does not change the phrase `definition of a square`. For legacy input with a name collision, disambiguate before formatting.

The [expression parser](../lath/terms.py) excludes `by`, `sorry`, `admit`, `let`, `fun`, `match`, `do`, `if`, `show` and `have` as term names. The [proof application parser](../lath/syntax.py) also excludes `auto` and `exact` inside explicit terms. Use `?name` to mark a missing proof. Standalone `sorry` and `admit` remain recognized as unfinished evidence. The [scope checker](../lath/check.py) also protects earlier declarations and built-in rule names from shadowing. These restrictions can still expose backend naming conflicts to an author. The stable protocol retains labels such as `lt`, `eq`, `succ` and `auto` for existing clients.

## Reading and generating Lean

Use these commands to compare the wording, original evidence and verification results.

```sh
python3 -m lath format benchmarks/fixtures/explicit/successor.lath
python3 -m lath from-lean examples/semantic/methods.lean
python3 -m lath from-lean examples/semantic/methods.lean --explicit
python3 -m lath to-lean examples/semantic/methods.lath
python3 -m lath roundtrip examples/semantic/methods.lean --backend worker
```

The first command prints a preview. Review changes to layout and comments before replacing a manuscript. The last command needs the [worker build](protocol.md#lean-adapter).

The [catalog](../lath/vocabulary.py) proposes a reading from the outer operation. The importer reconstructs the proof in the actual branch and compares the parsed terms exactly. For example, `Eq.symm totalValue` can become `by symmetry` only if the reverse equality is available and the selected evidence is `totalValue`. If there are two proofs of that equality and replay chooses the other, the output retains `by Lean Eq.symm totalValue`. For a nested equality proof, a second attempt can recover `by algebraic normalization` using the remaining budget. A one-premise application may become a `since` block when the same proof reconstructs.

Generated Lean still contains operations such as `calc`, `rfl`, `congrArg` and `Eq.symm`. [Search](reasons.md) and [verification](spec.md#4-scope-of-conversion-and-verification) expose the applied rules, bindings, generated proof, elaborated arguments and axiom dependencies. For supported terms with no recognized meaning, the explicit form preserves the application even if it cannot be checked locally. An unknown application leaves verification unsuccessful. Arbitrary tactic scripts fall outside the importer and produce a parse error. Keep the original file when conversion fails.

## Vocabulary audit

Run `python3 -m benchmarks.vocabulary` to reproduce the [structural counts at 483f7c9](../benchmarks/results/vocabulary-483f7c9.json). The fixed comparison uses the [five archived manuscripts](../benchmarks/fixtures/explicit) at `8c54210` and five additional completion problems. The second row reimports the Lean targets of the first row. The third row uses only the five top-level examples paired with their checked-in Lean sources.

| Corpus | Steps | Legacy structural spellings | Raw Lean reasons | Explicit backend escapes | Named methods | Local facts | Exact documents |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Archived comparison | 16 | 15 | 10 | 0 | 0 | 6 | 10/10 |
| Same proofs after import | 16 | 0 | 0 | 0 | 10 | 6 | 10/10 |
| Current top-level examples | 11 | 0 | 0 | 0 | 5 | 6 | 5/5 |

The 15 structural spellings comprised 12 calculation headers and three case labels. The raw reason count includes nine theorem applications and one `rfl`. Local fact names are author choices. The ten recovered method uses span nine distinct phrases. These counts describe the selected manuscripts. They do not predict coverage over Mathlib. The [completion benchmark](completion.md#evaluation) separately checks both directions with Lean.

There is no separately distributed Lath standard library yet. The audit covers the [40 arithmetic schemas](../lath/algebra.py), [basic equality and order rules](../lath/rules.py), [embedding and congruence rules](../lath/inference.py), [normalization](../lath/normalize.py), and the printers for the supported fragment. [Coverage tests](../tests/test_mathematical_reasons.py) check that every supported rule family has one method. Library identifiers remain visible in technical evidence, compatibility input, archived examples and exceptions where the exact choice of proof matters.

### Reading the proof on paper

Here is a manual rendering of the [four-step proof](../examples/semantic/methods.lath). Write `f(x) = x + 1` and abbreviate `total`, `bound` and `limit` by `t`, `b` and `L`.

> Let x, y, t, b and L be real numbers with x = y, t = y + 1, t ≤ b and b < L. Then f(x) = x + 1 = y + 1 = t ≤ b < L. The second equality follows by adding one to equal numbers, and the third reads the equation for t in reverse. The last bound is strict, so f(x) < L.

This rendering expands the intermediate bound hidden in `by transitivity`. The source gives the reader the mathematical operation but can omit the premise names. Use a calculation with the middle value written out when its choice is important. A bare `clearly` hides more of the argument. Names like `ih` in an older induction example require familiarity with a convention. A descriptive name such as `previousBound` helps a first-time reader. The compiler preserves authored names across conversion.

### Reader exercise

Two fresh AI readers of the same model each saw one version of that example without tools or external references. One saw the checked-in Lath. The other saw `calc` and the four explicit terms from the [paired Lean calculation](../examples/semantic/methods.lean) as Lath reasons. Both were told how to read omitted endpoints and asked for the domain and assumptions, quantified conclusion, evidence for each line, reason for strictness and the precise last line after a hypothetical replacement of its reason by the first one. The response limit was 160 English words.

| Input | Domain and premises | Conclusion | Decisive inference | Steps explained | Last line recalled |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mathematical wording | 1/1 | 1/1 | 1/1 | 4/4 | 1/1 |
| Older wording | 1/1 | 1/1 | 1/1 | 4/4 | 1/1 |

Both identified the strict final bound. The first three scores follow the [reader rubric](evaluation.md#reader-study). Each reader had seen the correct final line, so the last column measures recall. There were no human participants and no measurement of independent repair, time or tokens. One example per condition cannot establish a readability advantage. The [v1.0.0 plan](evaluation.md#readers-and-authors) calls for independent readers, unseen problems and actual repairs.

## Proposed operations outside the current grammar

These names describe candidate designs. They have no built-in proof behavior today. In particular, an identifier parsed as a reference supplies no evidence on its own.

| Proposed wording | Required meaning before adoption |
| --- | --- |
| `by extensionality` | For a type with a specified extensionality theorem, prove equality of all required observations. Require the theorem to determine the observations and expose every generated goal. |
| `by function extensionality` | For functions with the same domain and compatible codomain, prove pointwise equality at a fresh arbitrary argument. The fragment currently lacks function equality as a goal. |
| `by linear arithmetic` | Derive a linear relation from typed linear hypotheses using a checkable certificate. Preserve strictness and distinguish discrete from real domains. |
| `by nonlinear arithmetic` | Allow polynomial terms with a checked derivation of each auxiliary bound, including sign conditions. Failure is inconclusive. Algebraic normalization alone only covers identities. |
| `rewrite` | Use a proved equality in a specified direction at selected occurrences, preserve binding and expose any side conditions. |
| `substitute` | Eliminate a variable using an equality to a term free of that variable. Transport dependent facts and the target without capture. |
| `simplify` | Apply a documented, terminating or bounded collection of oriented equalities. Record the rules used and retain unresolved premises. |

Keep `symm`, `rw`, `subst`, `funext`, `linarith` and `nlinarith` out of preferred Lath syntax. A rule must have the mathematical contract above and a verifiable implementation before the printer can choose the corresponding wording.
