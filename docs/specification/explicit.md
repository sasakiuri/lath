# Compiling an explicit manuscript

The Linux Rust preview accepts one UTF-8 manuscript and a nonempty unit
identity. Use it when the manuscript supplies the proof steps. It uses
the [shared resolver](lowering.md), the [independent target comparison](correspondence.md)
and the [dependency audit](audit.md). The Rust service runs without
Python. Its verification backend is the pinned Lean worker.

## A proof with two intermediate facts

In [the set examples](../../crates/lath/examples/explicit/sets.lath),
the goal concerns an arbitrary member of A. The positivity assumption
applies to members of B.

```text
theorem positiveImage
  let A, B : Set ℝ
  let f : ℝ → ℝ
  assume subset : A ⊆ B
  assume positive : ∀ t : ℝ, t ∈ B → 0 < f(t)
  show ∀ x : ℝ, x ∈ A → 0 < f(x)
proof
  take x
  assume member : x ∈ A
  have inside : x ∈ B by inclusion subset member
  have atPoint : x ∈ B → 0 < f(x) by specialization positive at x
  by implication atPoint inside
end
```

The first `have` applies `subset` to the membership proof `member`. The
second instantiates `positive` at the same `x`. The final step applies the
resulting implication to `inside`. Reversing the inclusion would leave
the first step without its required evidence. Reordering the final two
arguments would put a membership proof where an implication is required.

## Calling the service

Use `lath_preview::explicit::compile(source, unit)` to inspect the generated
Lean and origin map. A successful compilation returns `state` equal to
`pending` and `verified` equal to false. To check a manuscript, call
`explicit::verify` with a [provisioned worker](../rust-worker.md) and the
same original input. Both functions return JSON values.

```rust
use lath_preview::{explicit, worker::Worker};
use std::time::Duration;

let source = "lemma keep\nlet P : Prop\nassume h : P\nshow P\nproof\nby h\nend\n";
let preview = explicit::compile(source, "Example");
assert_eq!(preview["state"], "pending");
assert_eq!(preview["verified"], false);

let mut worker = Worker::start(Duration::from_secs(90)).expect("pinned backend");
let report = explicit::verify(&mut worker, source, "Example");
assert_eq!(report["verified"], true);
```

Submit the original bytes, including comments and line endings. The
verifier derives its own targets and program. It accepts no replacement
claim, generated code, cached verdict or caller-supplied worker reply.
Changing the source starts a new comparison. A successful check of an
edited statement alone gives no assurance that the edit preserved the
earlier task.

## Proof steps

The [proof judgments](language.md#proof-judgments) specify the scope and
type of each step. Names refer to declaration or binder identities. A
statement's parameters and hypotheses are introduced in the written
order, including unused hypotheses. A fact is available only after its
reason or its nested proof has established the declared proposition.

| Written step | Evidence to check |
| --- | --- |
| `take x` | Introduce the bound scalar of a universal or the element of a subset proof. Taking an element alone gives no membership premise. |
| `choose y = t`, `choose t` | Check the witness in the previous scope and prove the body at that value. |
| `obtain x, h from e` | Eliminate an existential with a fresh witness and its property. Both are local to the remaining proof. |
| `assume h : P` | Introduce the premise of an implication or negation. |
| `have h : P` | Check a following reason or nested proof and retain its use sites. |
| `contradiction h` | Assume the negation of the goal locally and prove falsity. Audit the classical principle used. |
| `prove left`, `prove right` | Supply the selected disjunct. |
| `first part`, `second part` | Prove both conjuncts in separate branches. |
| `forward`, `backward` | Prove the two directions of an equivalence in order. |
| `cases e` | For disjunction use `case left` and `case right`. For weak order use `case strict inequality` and `case equality`. Keep the evidence for each alternative in its own branch. |
| `induction n` | For an arbitrary natural from `take`, prove the zero case and then the successor case under the predecessor hypothesis. The original variable leaves scope. |

Use `by h` to cite a proof in scope. The logical reasons name their
arguments explicitly. `implication`, `inclusion`, `conjunction` and
`contradiction` take two proofs in the written order. `first conjunct`
and `second conjunct` select projections. `forward direction` and
`backward direction` extract implications. `specialization u at t`
instantiates a universal. `falsity h` eliminates a proof of falsity.
The [logical examples](../../crates/lath/examples/explicit/logic.lath)
and [witness examples](../../crates/lath/examples/explicit/witnesses.lath)
show these rules in context.

### Calculations and explicit applications

The [strict bound](../../benchmarks/fixtures/explicit/strict_bound.lath)
uses an inherited endpoint.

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

The second link starts at `b`. A written left endpoint must agree with
the preceding right endpoint. An equality link preserves order, and a
strict link makes the composite strict. Check the resulting relation and
both outer endpoints against the goal. The legacy spelling `calc` means
`calculation`. The branch aliases `case lt`, `case eq` and `case succ`
mean the strict inequality, equality and successor cases respectively.

`by Lean` selects the restricted application grammar even if the head
spells a method. For example, `by Lean symmetry` cites a proof named
`symmetry`. Where unambiguous, `by Eq.symm h` and `by Lean Eq.symm h`
give the same evidence. Neither spelling accepts Lean commands or tactic
scripts. The [algebra examples](../../crates/lath/examples/explicit/algebra.lath)
illustrate the argument rules.

* `by Lean transfer (bridge original)` preserves the nested application,
  the argument order and the selected proof identities.
* `by Lean allPoints 0` uses the scalar domain of the universal. Use
  `by Lean allPoints ((0 : ℕ))` for an annotated argument or
  `by Lean allPoints (x + 1)` for a compound term. The outer parentheses
  group an argument. An unresolved numeral domain is an error.
* `by Nat.zero_le _` leaves one argument for Lean to infer. An unsolved
  placeholder blocks verification. A manuscript hole such as `?step`
  always remains open.

A local reference must be in scope at that step. The resolver allows
[particular library names](../../crates/lath/src/mir/diagnostics.rs) at
application heads, including nested heads. It permits `Add.add` and
`Mul.mul` as the first argument of `congrArg` or `congrFun`. Typing the
resulting application still requires Lean.

Four named reasons have direct translations. `reflexivity` proves equal
endpoints under equality or weak order. `adding one` proves a strict
successor bound. `nonnegativity of natural numbers` proves a lower bound
of zero. `monotonicity of the successor` needs the predecessor inequality
in the current context. The explicit compiler does no proof search.
Requests such as `by automatic reasoning`, its alias `by auto` and other
methods that need search remain open. Implicit conclusions with `clearly`,
`obviously`, `therefore` or a `since` block also need separate inference.

## Translation and origins

The [emitter](../../crates/lath/src/explicit/emit.rs) consumes a newly
resolved [MIR graph](mir.md). It retains declaration order and quotes
user names. The generated program imports `Mathlib.Data.Real.Basic`.
Definitions use `noncomputable def` with the actual body. A lemma or a
theorem becomes a Lean `theorem` with its full quantified statement,
followed by introductions and the structured proof. The typed rendering
keeps the [catalog](catalog.md) distinctions between sets and predicates,
operand order, numeral domains and explicit natural embeddings. Source
visibility stays in the original declaration inventory. The generated
program grants no cross-module access.

The version 1 report identifies the input by `unit` and `revision`, the
SHA-256 of the exact source bytes. `resolution` retains the syntax,
resolved nodes and obligations. `emission` contains LF-terminated Lean
`code`, ordered declaration `names` and an `origins` array.

* Each declaration, step, branch and reason has one row in MIR order.
  Join `id` to `resolution.mir.nodes` and use the corresponding step and
  reason IDs in `resolution.obligations` to inspect the premises and goal.
* Slice the input by `source` and `emission.code` by `generated`. Both
  pairs are half-open UTF-8 byte offsets. Declaration ranges include
  source visibility. Other source ranges follow the node's syntax origin.
* A generated block includes its children and may span several lines.
  Its range excludes initial indentation and the last line break.
  A reason locates the evidence expression within a line. For example,
  the final reason of `positiveImage` maps to `«atPoint» «inside»` inside
  the generated `exact` line.

## Reading verification evidence

Before emission, `verify` freezes two independently typed readings of the
original definitions and statements. It then submits the same generated
program twice in fresh command states of the same worker. The report
keeps `baseline`, `first`, `second` and `audit` for a completed replay.

Both checked endpoints must correspond to the frozen task. This includes
the values of definitions, quantifier and hypothesis order, implicit
arguments and selected instances. The audit follows transitive dependencies
of each declaration and lifted proof. It permits only `Classical.choice`,
`Quot.sound` and `propext` as foundation axioms. Replay requires distinct
ordered requests with identical parameters and matching results including
proof bodies, excluding timing measurements.

Read the top-level `state` and `verified` together. For a unit containing
theorems the inner audit can say `proof_replay_required` even on success.
Only the outer check combines that audit with exact proof replay.

| State | Interpretation |
| --- | --- |
| `pending` | Compilation produced a candidate. No kernel result is implied. |
| `incomplete` | Work remains, for example a hole, an unfinished dependency, a conjecture or a request for search. |
| `rejected` | The source, proof or mathematical evidence failed a check. Inspect `diagnostics`. |
| `unavailable` | The verifier could not obtain consistent current evidence, for example after worker failure or replay disagreement. |
| `verified` | Both proof checks, independent target comparison, dependency audit and replay succeeded. |

A failed proof leaves the truth of the proposition undecided. A checked
refutation would require separate evidence. The standalone path excludes
module directives, imported names, display equations, conjectural evidence
and user axioms. A saved JSON report is for inspection. It cannot authorize
a later revision or session.

## Public checks

From a provisioned Linux checkout run the following.

```sh
make backend
cargo build --release --locked --offline --example explicit_probe
python3 tools/qualify.py run R04
```

The [Rust controls](../../crates/lath/tests/explicit.rs)
cover explicit manuscripts and their origin maps, branch scope, argument
and witness changes, proof choice, illegal commands and holes. The
[comparison suite](../../tests/qualification_explicit.py) uses Python as
a development reference on the shared fragment. It includes paired Lean
examples, historical arithmetic inputs and both directions of natural
embedding lemmas. The [Rust probe](../../crates/lath/examples/explicit_probe.rs)
receives only the original manuscript strings. Compare ordered Core types
and bodies including binder kinds, universes and instance arguments. Also
compare dependencies and axiom use, and separately reconstruct the
transitive inventory for each root. Renaming bound variables or changing
graph sharing alone leaves the structural comparison unchanged.
