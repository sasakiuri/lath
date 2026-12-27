# Lath language and verification scope

Humans and AI agents edit the same source and use the same criteria to verify a proof. Even a one-step repair must preserve the assumptions and conclusion of the original theorem. The first two examples illustrate the syntax, shared intermediate representation, and scope of Lean conversion for real inequalities.

Prefer mathematical clarity over syntactic brevity. Every keyword should communicate its mathematical meaning. The [naming conventions and method catalog](naming.md) define the permitted inferences, including their premises and directions. Use mathematical notation and ordinary English in manuscripts. Keep backend operations in the generated evidence or an explicitly marked reference.

This page describes the runnable reference. The [v1.0.0 target contract](specification/README.md) separates planned extensions from current syntax.

The Rust preview also implements the versioned [real scalar extension](specification/real-scalars.md).
It includes implicit scalar parameters, qualified claim names and explicit
proofs about absolute values and maxima. The Python reference compiler
retains its historical fragment.

## 1. Chaining inequalities over the reals

> Let a, b, c be real numbers with a ≤ b and b < c. Then a ≤ b < c, so a < c.

**Lath**

```text
theorem strict_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  calculation
    a ≤ b  by hab
      < c  by hbc
end
```

**Lean** (both examples assume `import Mathlib.Data.Real.Basic`)

```lean
theorem strict_bound (a b c : ℝ) (hab : a ≤ b) (hbc : b < c) : a < c := by
  calc
    a ≤ b := hab
    _ < c := hbc
```

`let` introduces arbitrary real numbers. The second step takes its left side, `b`, from the right side of the first step. Each reason establishes its own inequality. The strict second step makes the entire chain strict, yielding `a < c`.

**Expected behavior when repairing a proof**

1. Change line 8 to `a < b  by hab`. The goal is `a < b`, but `hab` has type `a ≤ b`. The diagnostic `proof.reason_type_mismatch` identifies the gap. The truth of the goal remains open.
2. Offer `a ≤ b  by hab` as an unverified candidate. Try it on the first step of that revision and recheck the original theorem, including the rest of the chain. Strengthening `hab` to `a < b` disqualifies a repair because it excludes the equality case.
3. In a separate problem, change both `hbc` and the second step to `b ≤ c`. The chain now establishes only `a ≤ c`. A counterexample is easy to check by hand. Taking `a = b = c = 0` satisfies both assumptions and violates `a < c`.

## 2. Finding a larger real number

> Take any real number x. Choose y = x + 1. Since 1 is positive, x < y.

**Lath**

```text
theorem larger
  show ∀ x : ℝ, ∃ y : ℝ, x < y
proof
  take x
  choose x + 1
  calculation
    x < x + 1  by adding one
end
```

**Lean**

```lean
theorem larger : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  refine ⟨x + 1, ?_⟩
  calc
    x < x + 1 := lt_add_one x
```

Each quantifier binds its variable in the expression after the comma. In the proof, `take x` introduces an arbitrary `x : ℝ`. The witness in `choose x + 1` depends on that `x` and replaces `y` in the goal. The method `by adding one` constructs Mathlib's `lt_add_one x` to prove the remaining obligation `x < x + 1`. Lean's `?_` marks the goal that the following `calc` discharges.

Reverse the quantifiers to obtain `∃ y : ℝ, ∀ x : ℝ, x < y`. At the point of choosing the witness, `x` is still out of scope. Lath can flag this use of `x` in `choose x + 1`. Reordering the quantifiers again would change the statement. To see why the reversed claim is false, take `x = y` for any proposed `y`.

## 3. Grammar and semantics

Write each declaration header, assumption, proof action, and calculation step on its own line. In the grammar, `[ ]` marks an optional element and `{ }` means zero or more repetitions.

```ebnf
document  = { definition } { theorem }
definition = "define" name "(" name ": ℝ)" "=" term
theorem   = ("theorem" | "lemma") name
            [ "let" name { "," name } "∈" domain ]
            { "assume" name ":" relation }
            "show" { ("∀" | "∃") name (":" | "∈") domain "," } relation
            "proof" { action } ( conclusion | "by" reason | chain | cases | induction ) "end"
domain    = "ℝ" | "ℕ"
action    = "take" name | "choose" [ name "=" ] term
conclusion = ("clearly" | "obviously" | "therefore") relation
           | "since" relation relation "therefore" relation
chain     = "calculation" step { step }
cases     = "cases" name "case strict inequality" name chain "case equality" name chain
induction = "induction" name "case zero" chain "case successor" name name chain
step      = [ endpoint ] op endpoint "by" reason
relation  = endpoint op endpoint
endpoint  = term | "(↑" atom ": ℝ)" | "(↑(" term ": ℕ) : ℝ)"
op        = "≤" | "<=" | "<" | "="
term      = product { "+" product }
product   = power { ("*" | "×" | "·") power }
power     = (atom | name atom) [ "^" "2" ]
atom      = name | naturalNumeral | "(" term ")"
reason    = method | "automatic reasoning" | "Lean" application | application
          | "?" name | "sorry" | "admit"
method    = (* one complete phrase from the method catalog *)
application = reference { name | naturalNumeral | "_" | "(" term ")" | "(" application ")" }
reference = name { "." name }
```

This grammar describes preferred spellings. The parser also accepts the [older spellings](naming.md#compatibility-and-reserved-words). At least one declaration is required. Definitions precede theorems. Use spaces and LF or CRLF line endings. The following restrictions narrow the grammar.

- **Names and scope.** A name starts with an ASCII letter and continues with ASCII letters, digits or `_`. Assumptions can use the variables in `let`. Quantifiers in `show` have no scope over earlier assumptions. The checker rejects unbound names and shadowing of the built-in proof rules.
- **Types.** Parameters in one theorem have one domain. Use `let m, n ∈ ℕ` with optional assumptions or the single binder `∀ n ∈ ℕ` without parameters or assumptions. A closed natural goal may mark its first endpoint as `(0 : ℕ)`. Real quantifiers may alternate. The binder `∈` is a type annotation here, with no set-membership hypothesis. The [embedding](../examples/semantic/maps.lath) compares two entire natural endpoints cast to reals. Closed cast sources print as `(↑(1 : ℕ) : ℝ)`. Real goals, assumptions and calculation links need a real variable after unfolding to disambiguate numerals. A premise such as `since 0 < 1` acquires its type from the selected application.
- **Quantifiers.** Each universal requires `take` with the bound name. Each existential requires a witness in scope. The optional name in `choose y = x + 1` must be the next existential binder. Later choices and proof steps expand earlier witnesses. A choice introduces no equation into the assumptions.
- **Completion.** Each one-line conclusion requests a proof of its relation after substitution. A `since` block has three lines. Its middle relation must match the last relation after substitution, and the first must be a proved premise of the inference. The resulting step must reach the theorem goal. See [search and failure modes](completion.md).
- **Chains.** The first left endpoint is explicit. An omitted left endpoint inherits the previous right endpoint. All links must connect. A strict link gives a strict result, a weak link amid equalities gives a weak result, and equalities alone give equality. Both endpoints and the resulting relation must match the goal after unfolding.
- **Methods.** A standalone `by` line after the proof actions uses the remaining goal with all witnesses substituted. Inside a calculation the method applies only to the indicated link. A [named method](naming.md#method-catalog) constrains the final mathematical inference. Its premises must be proved within the remaining search budget and branch scope. For example, `by symmetry` requires the reverse equality. Even a direct assumption of the desired equality cannot replace that inference. `by automatic reasoning` leaves the choice of method open.
- **References.** Cite a local assumption or earlier theorem by name. Write `by Lean` followed by an application to supply an exact backend term. A full method phrase takes precedence over a bare reference of the same spelling. Use `by Lean symmetry` to cite an assumption named `symmetry`. Explicit terms can contain ordered arguments, parenthesized expressions and nested evidence. Qualification and placeholders are restricted to the supported fragment. See [examples](reasons.md).
- **Obligations.** `by ?first` names an open goal. Missing evidence, exhausted search, a hole, `sorry` or `admit` in any dependency prevents verification. The proof remains open even when the step is introduced by `clearly` or `obviously`.
- **Branches.** [Cases and induction](branches.md) introduce branch-local names. A split on a weak inequality produces a strict branch and an equality branch. Induction follows `take n` for the single natural binder. Both chains must close. Branches do not nest.

### Definitions

> Write b(x) = x + 1. For every real x, positivity of 1 gives x < x + 1 = b(x).

The [successor example](../examples/successor.lath) defines `bump` and proves `x < bump x`.

```text
define bump(x : ℝ) = x + 1
```

The real expression in the body must use exactly its parameter after unfolding. It may call earlier definitions. Write `bump x` or `bump (x + y)` for application. Recursive and forward references are excluded. The editor shows the original expression in `writtenGoal` when unfolding changes the local `goal`. Replacing the body by `x` invalidates the final equality. Even a valid replacement definition yields `definition.changed` when compared against the original.

Lean receives a `noncomputable def` of type `ℝ → ℝ`. A separate equality proved by `rfl` checks its body at an arbitrary argument. The comparison of manuscripts checks the ordered definitions structurally, including the parameter name.

## 4. Scope of conversion and verification

Both parsers produce a shared document with ordered statements, quantifier actions and proof steps. The [mathematical intermediate representation (MIR v1)](mir.md) projects this document and its local analysis into typed expressions with scoped identifiers. A quantifier introduces a binder for its body. A witness can depend only on variables already in scope. A branch's local assumptions are visible only in that branch. Exporting MIR leaves verification open. The current printers still consume the shared document.

| Design question | Shared MIR | Direct use of Lean syntax trees or typed expressions |
| --- | --- | --- |
| Can we locate a faulty step in a chain? | Each step retains its source location and reason. We must implement chain rules separately. | We can reuse Lean's type checker. We need a source map to trace an elaborated application of transitivity to a step. |
| Can we recover the dependencies of a witness? | We keep quantifier order and the witness term. The grammar restricts which terms we can represent. | We can use Lean's binding and substitution machinery. We need rules to recover `take` and `choose` from arbitrary proof terms. |

Verification uses the statement from before the repair as its baseline. It compares the declaration name, variables, named assumptions, quantifiers and bound variables, and conclusion structurally and in order. Even renaming a variable or making a mathematically equivalent change counts as a difference. Readers can use the paired examples above to check whether the formalization matches the intended mathematics.

Use `import Mathlib.Data.Real.Basic` as the only import. The importer accepts theorem and lemma headers with explicit real or natural parameters and named hypotheses. A header may wrap onto indented continuation lines. It accepts direct reasons such as `:= lt_of_le_of_lt hab hbc` or `:= by exact lt_of_le_of_lt hab hbc` and turns each into one calculation step. For reflexivity it accepts `:= rfl`, `:= by rfl` and a single indented `rfl` after `:= by`. It also recognizes the proof layouts in the paired examples, including `intro`, `refine ⟨term, ?_⟩`, and two restricted branching constructs. Use two spaces for actions and `calc`, four for calculation steps, and six for steps in branches. Other imports, general tactics, block comments, and arbitrary Lean commands produce errors.

When importing a proof, the head of its application suggests a method. Lath replays the proposed inference on the expanded goal using its domain, the in-scope hypotheses and the chosen witnesses. A single premise may become a visible `since` clause. A composed equality may be recovered by algebraic normalization. The printer uses a reading only when replay reconstructs the exact parsed proof term, including the choice of evidence. Invalid scope or ambiguous types block this recovery. When recovery fails, the printer preserves the term with `by Lean`. A preserved unknown reference remains unresolved. Use `from-lean --explicit` to skip recovery or `format` to preview canonical Lath on standard output. Neither command certifies a proof.

Round trips compare declarations, proof structure, line comments, source text, and axiom lists separately. The original Lean source and the regenerated Lean version must both pass Lean. Rendering normalizes whitespace, groups parameters, turns `<=` into `≤`, and omits repeated left sides. It preserves the text and order of `--` comments, which may move to separate lines. Blank-line positions and the spelling of direct proofs may change. `proofPreserved` compares the actions, branch structure, expanded left sides and materialized proof terms in the intermediate representation. Natural wording and an explicit `since` clause can change if the same proof reconstructs without them. No original-source sidecar is needed. A single-step edit preserves the surrounding source.

A completed proof requires an unchanged statement and definitions, no open obligations, successful Lean verification including dependencies, and an acceptable axiom audit for every declaration. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. If the verifier cannot run, the result remains unknown. Failed verification alone does not establish a counterexample.

The default verifier reads `#print axioms`. The [structured worker](protocol.md) uses Lean's checked environment and `collectAxioms`. Both check independently encoded examples for theorem types and definition bodies. Worker round trips additionally require `corePreserved`, an exact comparison of elaborated types, universe parameters and definition bodies. This field is null when structured evidence is unavailable. Neither alpha-equivalence in MIR tooling nor a matching search candidate authorizes an edit.

## 5. Evaluation plan

Report the two development examples separately from unseen problems. Compare Lath with writing Lean directly using the same problems, model, libraries, time limit, and token budget. Record first-pass successes out of all attempts, successful repairs within budget out of all initial failures, verification calls, and tokens consumed. Count changed statements and remaining obligations as failures. Evaluate readability separately by asking readers to explain the assumptions, conclusion, and key inference. See the [replayable pilot](evaluation.md) and [completion benchmark](completion.md#evaluation) for observed results and limits. The [vocabulary audit](naming.md#vocabulary-audit) separates spelling changes and proof reconstruction from reader comprehension.
