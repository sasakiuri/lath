# Deriving proof steps in the Rust preview

Use the [derivation service](../../crates/lath/src/derive/mod.rs) when
a manuscript names an inference or leaves a step to bounded search.
The service builds a Lean proof term for each such step. Only verification
can establish that the complete program proves the original claims.
The [completion report](completion.md) connects each obligation to this
trace and to the declaration evidence available after verification.

## Reading a derivation

Consider this theorem from the [reasoning examples](../../examples/semantic/reasoning.lath).

```text
theorem increase
  let x, u, v ∈ ℝ
  assume hu : 0 < u
  assume hv : 0 < v
  show x < x + u * v
proof
  since 0 < u * v
    x < x + u * v
  therefore x < x + u * v
end
```

The first line needs both sign assumptions. The middle line uses positivity
of the product to show that adding it strictly increases `x`. The
[resolver](lowering.md) requires the middle and final formulas to agree
with the current goal after substitution and reduction. Removing `hv`
leaves the product's sign unproved. Replacing the premise by `x = x`
leaves a true but unused premise, which also fails.

The two obligations share a step ID. The first has name `premise` and is
proved in the original context. For the second, named `since`, the engine
first offers that proof as a local fact. It accepts a derivation only if
the final inference uses that proof as a direct premise. The following projection of the
second entry's `links` shows the rule, ordered input indices and Lean term.

```json
[
  {"rule":"local","inputs":[],"term":"«hu»"},
  {"rule":"local","inputs":[],"term":"«hv»"},
  {"rule":"mul_pos","inputs":[0,1],"term":"_root_.mul_pos «hu» «hv»"},
  {"rule":"lt_add_of_pos_right","inputs":[2],"term":"_root_.lt_add_of_pos_right «x» (_root_.mul_pos «hu» «hv»)"}
]
```

Here `root` is 3. Link 2 carries the step ID as its source. The proof of
the product bound remains inspectable. In the [witness example](../../examples/semantic/larger.lath)
the chosen `y` reduces to `x + 1`. The proof must still use the stated
real premise `0 < 1` even though `lt_add_one` alone proves the bound.

## API and evidence

Both functions in `lath_preview::derive` return `serde_json::Value`.
Supply the original UTF-8 source, a nonempty unit identity and a work
budget. Pass 512 for the [language default](language.md#proof-judgments).

```rust
use lath_preview::{derive, worker::Worker};
use std::time::Duration;

let source = "lemma swapSummands\nlet a, b : ℕ\nshow a + b = b + a\nproof\nby commutativity of addition\nend\n";
let unit = "Example";
let budget: u16 = 512;
let draft = derive::compile(source, unit, budget);
assert_eq!(draft["state"], "pending");
assert_eq!(draft["verified"], false);
assert_eq!(draft["derivations"][0]["links"][0]["rule"], "add_comm");

let mut worker = Worker::start(Duration::from_secs(180)).expect("pinned backend");
let report = derive::verify(&mut worker, source, unit, budget);
assert_eq!(report["state"], "verified");
assert_eq!(report["verified"], true);
```

The JSON extends the [explicit compiler report](explicit.md#translation-and-origins)
with `derivations`. Version 1 retains `unit`, `revision` (the SHA-256 of
the source bytes), `state`, `verified`, `diagnostics`, `resolution`,
`emission`, `baseline`, `first`, `second` and `audit`. Unreached stages can
be null. `compile` needs no Lean process. It produces a candidate with
`emission.code`, `emission.names` and the source map `emission.origins`
when all steps can be rendered.

`verify` resolves the manuscript again and freezes the
[independent targets](correspondence.md) before deriving terms. It accepts
no saved trace, replacement target, generated code or prior verdict. Both
worker requests must check the same generated program in fresh command
states. Their ordered responses must agree, including the proof bodies
and excluding timing measurements. Require correspondence to the frozen
task and a complete [dependency and axiom audit](audit.md) of each
declaration and lifted proof. The foundation permits only `propext`,
`Classical.choice` and `Quot.sound`. Read the outer `state` and `verified`
together. Only `verified` with boolean true establishes success.

### Trace fields

The [planner](../../crates/lath/src/derive/plan.rs) visits
`resolution.obligations` in order. Each attempted inference records the
following fields in the `derivations` array.

| Field | Meaning |
| --- | --- |
| `step`, `reason`, `name` | MIR owner and reason IDs and the obligation name. An implicit reason has a null ID. Join by step and name for the two rows of a `since` block. |
| `goal`, `reduced` | The typed obligation after witness substitution and the target after local reduction. References carry identities. Numerals retain their domain. |
| `work`, `budget` | Units spent and the requested bound. For `since` the second count includes work spent proving the premise. |
| `links`, `root` | A successful derivation in postorder and the zero-based index of its conclusion. |
| `error` | Failure code in place of a completed proof when inference fails. |
| `blockedOn` | For `derive.unresolved`, the first recorded unsolved direct premise or null when the search identified none. |

Each link retains a typed `goal`, a `rule`, the generated `term`, a
`source` identity when available and an `inputs` array. Every input index
points to an earlier link in the same entry. Follow inputs in order to
recover the evidence for each premise. Local references identify the
chosen proof. A generated application usually has null `source`. Compare
the root goal with `reduced` up to renaming bound variables. Join the
step or reason ID to `emission.origins` for half-open UTF-8 byte ranges.
The trace describes the chosen proof. Failed alternatives consume work
without contributing premises. A failure before inference can leave the
trace empty. Earlier entries cannot certify a failed manuscript.

## Explicit and inferred proofs

The [explicit path](explicit.md#proof-steps) checks written introductions,
eliminations, nested proofs, cases, induction and calculations. It also
handles named references, the logical reasons with supplied arguments and
the restricted `by Lean` application grammar. These steps keep their
written evidence and produce no separate search entry. In a calculation,
each inferred link gets its own entry. The surrounding block still checks
the endpoints and the resulting relation.

`explicit::compile` handles four methods directly, namely `reflexivity`,
`adding one`, `nonnegativity of natural numbers` and
`monotonicity of the successor`. The derivation service records inferences for all 42 base methods,
including these four. A method constrains the final inference. A local
proof of the target cannot substitute for a different requested reason.
Write `by h` to select that exact proof.

`by automatic reasoning`, its alias `by auto` and the conclusions
`clearly`, `obviously` and `therefore` allow the service to select a
derivation. A displayed conclusion must match the remaining goal.
Assumptions are tried in scope order. Local definitions, composition
and membership reduce through the [shared MIR logic](../../crates/lath/src/mir/logic.rs).
Bound identities prevent capture and branch-local facts stay in scope
only for their branch. Use `take`, `choose`, `obtain` and
`specialization` for the explicit quantified steps. Automatic reasoning
does not enumerate witnesses or universal instances.

### Automatic propositional proofs

The [propositional rules](../../crates/lath/src/derive/logic.rs) apply
to goals outside the equality and order procedures. For example, compare
this short proof with the [written cases](../../crates/lath/examples/explicit/logic.lath).

```text
theorem exchangeAlternatives
  let P, Q : Prop
  assume either : P ∨ Q
  show Q ∨ P
proof
  by automatic reasoning
end
```

The proof uses `Or.elim` with two functions. In the left case it introduces
the right alternative using the local proof of `P`. The right case uses
the local proof of `Q` to introduce the left alternative. The temporary
assumptions appear as `assumption` links when used. A `fun` link
discharges the assumption of each case. Search skips splitting a
disjunction if either alternative is already available.

Other rules construct and project conjunctions, introduce and apply
implications, and prove equivalences by establishing both directions.
An equivalence in scope supplies both implications. To prove a negation,
search introduces the proposition locally and seeks falsity. A proof
and its negation give falsity, which can discharge a goal. For a direct
double negation of the goal, the engine may use
`Classical.byContradiction`. Its dependencies undergo the same audit.

For `=`, `<` and `≤`, automatic search tries direct rules, local chains
and arithmetic laws, including embeddings. Equality also admits
congruence and normalization. Use explicit intermediate facts when an
order proof requires a logical elimination such as projecting a bound
from a conjunction.

## Method catalog

These are the 42 base phrases after `by`. The [naming guide](../naming.md#method-catalog)
gives further examples. Each variable in a rule can stand for a typed
compound expression. The base arithmetic rules operate within one of `ℕ`
and `ℝ`. See [integers](integers.md) for the scalar extension.
Repeated operands must coincide after reduction, including casts.

| Method | Required proof or shape |
| --- | --- |
| `reflexivity` | Equal endpoints under `=` or `≤`. Equality also admits [bounded closed computations](integers.md#closed-equalities) in ℕ and ℤ. |
| `symmetry` | Reverse a local equality or an unconditional arithmetic identity. |
| `transitivity` | Compose two to eight local links with shared endpoints. |
| `congruence` | Prove corresponding arguments equal under `+`, `*` or `^ 2`. |
| `weakening a strict inequality` | Prove `a < b` to obtain `a ≤ b`. |
| `weakening equality to an inequality` | Prove `a = b` to obtain `a ≤ b`. |
| `algebraic normalization` | Derive equalities to a common ordered sum of products. |
| `commutativity of addition`, `commutativity of multiplication` | Exchange both operands of the named operation. |
| `associativity of addition`, `associativity of multiplication` | Regroup from the left to the right. |
| `exchanging the first two summands`, `exchanging the first two factors` | Swap the first two operands of a right-associated expression. |
| `exchanging the last two summands`, `exchanging the last two factors` | Swap the last two operands of a left-associated expression. |
| `doubling` | Expand `2 * a` or `a * 2` to `a + a`. |
| `definition of a square` | Expand `a ^ 2` to `a * a`. |
| `left distributivity`, `right distributivity` | Expand `a * (b + c)` or `(a + b) * c`, respectively. |
| `additive identity`, `multiplicative identity` | Remove a summand 0 or factor 1 on either side. |
| `multiplication by zero` | A product with either factor zero equals zero. |
| `positivity of one`, `nonnegativity of one` | Establish `0 < 1` or `0 ≤ 1` in a determined domain. |
| `adding one` | Establish `a < a + 1`. |
| `adding a positive quantity`, `adding a nonnegative quantity` | Prove the added summand positive or nonnegative to obtain a strict or weak increase, on either side. |
| `monotonicity of addition`, `strict monotonicity of addition` | Compare corresponding summands. The strict result needs at least one strict comparison. |
| `multiplication by a nonnegative quantity`, `multiplication by a positive quantity` | Prove the weak or strict comparison, then the corresponding sign of the common multiplier on the same side. |
| `positivity of a sum`, `nonnegativity of a sum` | Prove the corresponding sign of both summands. |
| `positivity of a product`, `nonnegativity of a product` | Prove the corresponding sign of both factors. |
| `nonnegativity of squares` | Prove `0 ≤ a ^ 2` or `0 ≤ a * a` without a sign premise. |
| `nonnegativity of natural numbers` | Establish `0 ≤ n` in `ℕ`. |
| `monotonicity of the successor` | Lift a local `m ≤ n` to `m + 1 ≤ n + 1` in `ℕ`. |
| `order preservation under the natural embedding`, `order reflection under the natural embedding` | Transport `<` or `≤` from a local natural comparison to the real images or back, respectively. |
| `equality preservation under the natural embedding`, `injectivity of the natural embedding` | Transport local equality from naturals to real images or back, respectively. |

### Real inequality steps

The Rust preview adds three named methods for real inequalities. They
apply only when requested. The [worked manuscript](../milestones/SignedOrder.lath)
and its [Lean reference](../milestones/SignedOrder.lean) include both
sides of a common factor and all four ways to add weak or strict bounds.

```lath
theorem leftNegative
  let x, y, c ∈ ℝ
  assume h : x < y
  assume hc : c < 0
  show c * y < c * x
proof
  by multiplication by a negative quantity
end
```

* `multiplication by a negative quantity` takes `x < y` and `c < 0` to
  `c * y < c * x` or `y * c < x * c`.
* `multiplication by a nonpositive quantity` takes `x ≤ y` and `c ≤ 0`
  to the corresponding reversed weak comparison. A nonnegative factor
  preserves the direction of `≤`. Both weak methods allow a local strict
  comparison as evidence by recording its weakening. Multiplying by
  zero produces equal values. A proof of `0 ≤ c` leaves `0 < c` open
  for strict positive multiplication.
* `multiplication of inequalities` compares `a * c` with `b * d`.
  Each of the two comparisons and both sign obligations must hold.
  Each row below shows one supported proof. A strict local premise can
  discharge a weak obligation through a recorded weakening.

| Comparisons | Signs | Intermediate product |
| --- | --- | --- |
| `a ≤ b`, `c ≤ d` | `0 ≤ c`, `0 ≤ b` | `a * c ≤ b * c ≤ b * d` |
| `a < b`, `c ≤ d` | `0 < c`, `0 ≤ b` | `a * c < b * c ≤ b * d` |
| `a ≤ b`, `c < d` | `0 < a`, `0 ≤ d` | `a * c < a * d ≤ b * d` |

```sh
p=docs/milestones/SignedOrder.lath
target/release/lath-preview inspect "$p" possiblyZero s1 --json
target/release/lath-preview explain "$p" productStrictSecond s1 --json
```

The optional `inequality` field of the selected step and hover data
describes the actual proof trace. Conditions are in proof argument order.
Each names its trace link and the source IDs, names and statements of
the local facts it uses. A factor refers to its sign condition by zero-based
index. The product chain displays the comparison justified by those signs.
When an attempt leaves a premise open, `missing` gives the typed goal
and its rendering. The view never certifies a proof. No operand, sign
or premise is recovered from the wording of the goal alone.

### Chaining and search

The [chain search](../../crates/lath/src/derive/chains.rs) is breadth first.
It can reverse an equality and turn it into a weak bound. Equality goals
require equality throughout. A strict goal needs a strict link. Named
weak transitivity excludes strict links. Automatic search can weaken a
strict result explicitly. A direct two-input rule may reuse a premise.
Longer named searches stop when they reach the target. They cannot
extend a single fact by leaving and revisiting either endpoint.

The [arithmetic rules](../../crates/lath/src/derive/algebra.rs) bind
operands from the conclusion and derive side conditions recursively.
Both [embedding endpoints](../../examples/semantic/maps.lath) must cast
the entire natural term. For example, a fact `m < n` yields
`(↑m : ℝ) < (↑n : ℝ)` by `Nat.cast_lt.mpr`. Reflection uses
`Nat.cast_lt.mp` on the exact comparison of the images.

The [normalizer](../../crates/lath/src/derive/normalize.rs) expands
squares, doubles and products over sums, removes units and zeros,
reassociates and orders factors and summands. It lifts rewrites through
unchanged context, reverses the right derivation and composes at matching
endpoints. Every rewrite needs a proof. Unequal normal forms leave this
method unresolved.

A generated scalar conclusion uses a one-link calculation with the
typed endpoints. Parentheses follow operator precedence and associativity
while preserving the complete expression tree. A purely numeric subproof
keeps its own domain annotations. When another operand already fixes that
domain, Lean resolves the numeral within the operation. These choices
matter for reproducible instance selection.

## Polynomial identities

For a difference of two squares, keep the polynomial in its original
form. The example uses one observation in [least squares](../milestones/LeastSquares.lean).

```lath
lemma oneRow
  let x, y, t, a ∈ ℝ
  show (y - t * x) ^ 2 - (y - a * x) ^ 2 = (t - a) * ((t + a) * x ^ 2 - 2 * (x * y))
proof
  by algebraic normalization
end
```

The [manuscript](../milestones/Polynomials.lath) includes this identity
over both ℝ and ℚ. The [independent Lean proof](../milestones/Polynomials.lean)
uses the difference of squares directly. Run the following commands with
the preview on the executable path.

```sh
lath-preview verify docs/milestones/Polynomials.lath --json
lath-preview inspect docs/milestones/Polynomials.lath oneRow s1 --json
```

The `calculation` field of inspection follows the outer equality chain
from the original left side to the original right side. Each line gives
`from`, `to`, the zero-based proof `link`, its `rule` and whether the link
is traversed in `reverse`. Inspect the inputs of a congruence link to see
the calculation inside an expression. The final chain can therefore be
shorter than the full derivation.

Lean presentation retains `^ (2 : ℕ)`. In particular, a bare exponent
over ℚ can select `Monoid.toNatPow` instead of `Rat.instPowNat`. Retain
the instance even when the two operations give the same value.

The method replaces subtraction by addition of the negative, distributes
products and signs, and orders the products. Equal products with opposite
signs cancel. For instance the two expansions both contain `y * y`.
Those terms cancel in their difference. The two occurrences of the term
with factors `t`, `x`, `y` each carry a minus sign. They account for the
factor `2` on the right. The proof uses the equality laws of the scalar
type. The rule for subtraction does not apply to truncated subtraction
on ℕ.

If ordered sums still differ, the method can expand small natural
coefficients into sums of units using the successor law and `1 + 1 = 2`.
The largest coefficient expanded this way is 16. Division, casts and
function applications can be carried as fixed operands. No denominator
is cancelled by this method.

Every link needs a proof term and explicitly records its inputs. The
normalizer remembers which typed expressions are already in normal form
for the current pass. Reaching such an expression from a different term
still needs its own proof. The signed and coefficient passes admit up to
512 proof links and 24,576 characters per composed proof. Each scalar
expression is limited to 511 nodes, 4,096 characters and depth 64.
Recursive normalization and generated proof parentheses also have depth
limit 64. The caller's work budget applies throughout, including the
second pass. A resource limit leaves the goal open without an emission.
A different coefficient can leave distinct normal forms and an unresolved
goal. The language accepts only a square in the exponent position.

## Bounds and failures

The budget is per inferred step. A `since` pair shares it. The API accepts
0 through 4096 work units. Zero prevents the first inference. Inspecting
facts, trying rules, traversing chains, normalizing and constructing proof
steps all consume work. Recursive search stops at eight active calls and
avoids revisiting an active goal with the same number of facts. The
original semiring pass admits 128 links and proof terms up to 4,096
characters. The [polynomial](#polynomial-identities) limits apply to
rational expressions, signed real expressions and coefficient expansion.
The general proof builder limits
an individual generated term to 32,768 bytes. It charges a 4 MiB allowance
per engine for premises and proof data. The planner limits serialized
successful trace entries to 64 MiB in total. Resource limits apply even
when the remaining work budget is positive.

| Diagnostic | Interpretation |
| --- | --- |
| `derive.budget` | The requested work bound exceeds 4096. |
| `derive.exhausted` | An attempted operation needed more work than remained. |
| `derive.unresolved` | The bounded alternatives yielded no derivation for the requested inference. |
| `derive.depth` | A branch would exceed eight active calls. |
| `derive.limit` | A separate expression, proof or storage limit was reached. |
| `derive.invalid` | The planner could not build a consistent typed derivation. |

An unresolved step leaves the manuscript incomplete. A hole, conjecture
or unfinished dependency cannot enter search as evidence. Keep
`incomplete`, `rejected` and `unavailable` distinct as described in the
[verification report](explicit.md#reading-verification-evidence). None
establishes falsity.

## Public checks

In a provisioned checkout build the
[qualification probe](../../crates/lath/examples/derive_probe.rs) and run
the [public suite](../../tests/qualification_derivations.py).

```sh
cargo build --release --offline --locked --example derive_probe
python3 tools/qualify.py run N02
```

The probe accepts `compile` or `verify` and reads a nonempty JSON array
on standard input. Each object supplies only `source`, `unit` and `budget`.
It writes a report array in input order. This is a development interface.
The [toolchain contract](toolchain.md) describes the distribution CLI.
