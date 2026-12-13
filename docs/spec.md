# Lath language and verification scope

Humans and AI agents edit the same source and use the same criteria to verify a proof. Even a one-step repair must preserve the assumptions and conclusion of the original theorem. The first two examples illustrate the syntax, shared intermediate representation, and scope of Lean conversion for real inequalities.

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
  calc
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
  calc
    x < x + 1  by lt_add_one x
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

Each quantifier binds its variable in the expression after the comma. In the proof, `take x` introduces an arbitrary `x : ℝ`. The witness in `choose x + 1` depends on that `x` and replaces `y` in the goal. Mathlib's `lt_add_one x` proves the remaining obligation `x < x + 1`. Lean's `?_` marks the goal that the following `calc` discharges.

Reverse the quantifiers to obtain `∃ y : ℝ, ∀ x : ℝ, x < y`. At the point of choosing the witness, `x` is still out of scope. Lath can flag this use of `x` in `choose x + 1`. Reordering the quantifiers again would change the statement. To see why the reversed claim is false, take `x = y` for any proposed `y`.

## 3. Grammar and semantics

Write each declaration header, assumption, proof action, and calculation step on its own line. In the grammar, `[ ]` marks an optional element and `{ }` means zero or more repetitions.

```ebnf
document = { definition } { theorem }
definition = "define" name "(" name ": ℝ)" "=" name { "+ 1" }
theorem  = ("theorem" | "lemma") name
           [ "let" name { "," name } "∈ ℝ" ]
           { "assume" name ":" relation }
           "show" ( { ("∀" | "∃") name ": ℝ," } | "∀" name ": ℕ," ) relation
           "proof" { action } ( chain | cases | induction ) "end"
action   = "take" name | "choose" term
chain    = "calc" step { step }
cases    = "cases" name "case lt" name chain "case eq" name chain
induction = "induction" name "case zero" chain "case succ" name name chain
step     = [ term ] op term "by" reason
relation = term op term
op       = "≤" | "<=" | "<" | "="
term     = (name [ name ] | "0" | "1") { "+ 1" }
reason   = name { name } | "?" name | "sorry" | "admit"
         | ("Eq.symm" | "Eq.trans") name { name }
         | "Nat.zero_le _" | "Nat.succ_le_succ" name
```

At least one declaration is required. Definitions precede theorems. Use spaces within each line and LF or CRLF between lines. The following restrictions narrow the grammar.

- **Names.** A `name` starts with an ASCII letter and continues with ASCII letters, digits, or `_`. Only real variables declared by `let` are available in assumptions. A quantifier in `show` has no scope over earlier assumptions. Undeclared names never introduce implicit variables or assumptions.
- **Types.** Terms denote real numbers except in the single natural binder form. Relations denote propositions. Both sides of `0 < 1` are purely numeric, so Lean could infer natural numbers. Lath excludes such comparisons in real chains, even after witness substitution.
- **Quantifiers.** Process quantifiers from the outside in. Each `∀` requires `take` with the bound name. Each `∃` requires `choose` with a real term in scope at that point. Prove the goal after substitution with `calc`. Natural claims have a single `∀ n : ℕ` binder, no real parameters or assumptions, and no applications of real functions.
- **Chains.** Write the first left side explicitly. Later steps may omit it only when it matches the preceding right side. All adjacent endpoints must match. The composite relation is `<` if any step is strict and `≤` if a weak step occurs without a strict one. A chain of equalities gives `=`. Check both endpoints and the relation against the goal.
- **Reasons.** Cite an assumption, use a [supported rule](reasons.md), or apply a previous unquantified lemma. Pass each argument by writing its name in order. For example, `helper a b hab` supplies two real numbers and a proof of an assumption. `by ?first` introduces a named hole. An open hole, `sorry`, or `admit` anywhere in a dependency prevents completion.

- **Branches.** [Cases and induction](branches.md) introduce branch-local names. Both chains must close. The cases form splits a named real `≤` assumption in an unquantified theorem. Induction follows `take n` and splits the natural claim into a base case and a successor step. Branches do not nest.

### Definitions

> Write b(x) = x + 1. For every real x, positivity of 1 gives x < x + 1 = b(x).

The [successor example](../examples/successor.lath) defines `bump` and proves `x < bump x`.

```text
define bump(x : ℝ) = x + 1
```

The body must be the parameter followed by zero or more increments. Apply the function to a variable by writing `bump x`. This first-order fragment has no recursion. The editor shows the original expression in `writtenGoal` when unfolding changes the local `goal`. Replacing the body by `x` invalidates the final equality. Even a valid replacement definition yields `definition.changed` when compared against the original.

Lean receives a `noncomputable def` of type `ℝ → ℝ`. A separate equality proved by `rfl` checks its body at an arbitrary argument. The comparison of manuscripts checks the ordered definitions structurally, including the parameter name.

## 4. Scope of conversion and verification

A shared mathematical intermediate representation (MIR) records the statement, quantifier actions, and each step's goal and reason in order. This lets us compare the same structures in both directions and explain local errors without starting Lean.

| Design question | Shared MIR | Direct use of Lean syntax trees or typed expressions |
| --- | --- | --- |
| Can we locate a faulty step in a chain? | Each step retains its source location and reason. We must implement chain rules separately. | We can reuse Lean's type checker. We need a source map to trace an elaborated application of transitivity to a step. |
| Can we recover the dependencies of a witness? | We keep quantifier order and the witness term. The grammar restricts which terms we can represent. | We can use Lean's binding and substitution machinery. We need rules to recover `take` and `choose` from arbitrary proof terms. |

Verification uses the statement from before the repair as its baseline. It compares the declaration name, variables, named assumptions, quantifiers and bound variables, and conclusion structurally and in order. Even renaming a variable or making a mathematically equivalent change counts as a difference. Readers can use the paired examples above to check whether the formalization matches the intended mathematics.

Use `import Mathlib.Data.Real.Basic` as the only import. The importer accepts theorem and lemma headers with explicit real parameters and named hypotheses. A header may wrap onto indented continuation lines. It accepts direct reasons such as `:= lt_of_le_of_lt hab hbc` or `:= by exact lt_of_le_of_lt hab hbc` and turns each into one calculation step. It also recognizes the proof layouts in the paired examples, including `intro`, `refine ⟨term, ?_⟩`, and two restricted branching constructs. Use two spaces for actions and `calc`, four for calculation steps, and six for steps in branches. Other imports, general tactics, block comments, and arbitrary Lean commands produce errors.

Round trips compare declarations, proof structure, line comments, source text, and axiom lists separately. The original Lean source and the regenerated Lean version must both pass Lean. Rendering normalizes whitespace, groups real parameters, turns `<=` into `≤`, and omits repeated left sides. It preserves the text and order of `--` comments, which may move to separate lines. Blank-line positions and the spelling of direct proofs may change. `proofPreserved` compares the actions, branch structure, expanded left sides and reasons in the intermediate representation. No original-source sidecar is needed. A single-step edit preserves the surrounding source.

A completed proof requires an unchanged statement, no open obligations, successful Lean verification including dependencies, and an acceptable `#print axioms` result for every theorem. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. If the verifier cannot run, the result remains unknown. Failed verification alone does not establish a counterexample.

## 5. Evaluation plan

Report the two development examples separately from unseen problems. Compare Lath with writing Lean directly using the same problems, model, libraries, time limit, and token budget. Record first-pass successes out of all attempts, successful repairs within budget out of all initial failures, verification calls, and tokens consumed. Count changed statements and remaining obligations as failures. Evaluate readability separately by asking readers to explain the assumptions, conclusion, and key inference. See the [replayable pilot](evaluation.md) for observed results and limits.
