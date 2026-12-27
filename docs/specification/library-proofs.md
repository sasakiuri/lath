# Proofs using a project library, version 1

A library proof uses imported definitions and theorems at a project's
own Lean pin. Its source is a manuscript under the `libraryModule`
alternative of [document](grammar.toml). Its explicit namespace separates
it from an ordinary module with scalar declarations. Ordinary resolution
reports `module.environment` when it encounters such a manuscript.
A successful parse gives no permission to load a module or trust a claim.

## A first example

[Alternatives.lath](../../tests/formal/Alternatives.lath) rules out a
natural number which is neither zero nor positive. The two exclusions
are separate facts about one witness.

```text
module Examples.Alternatives
import Mathlib.Data.Real.Basic
namespace Examples
use Nat.eq_zero_or_pos as alternatives

theorem impossible
  show ¬ (∃ n : ℕ, ¬ n = 0 ∧ ¬ 0 < n)
proof
  assume proposed
  obtain n, nonzero, nonpositive from proposed
  cases alternatives(n)
  case left zero
    by contradiction nonzero zero
  case right positive
    by contradiction nonpositive positive
end
```

Replacing `nonpositive` in the final line with `nonzero` still parses.
A proof of positivity cannot refute equality to zero by that application.
Referring to `zero` in the right branch is a scope error. Dropping the
second branch is a syntax error. All three changes prevent verification.

## Declarations and scope

List imports before the single namespace. Use `universe u` for a named
universe and `Type(u)` for the corresponding sort. A `use` line gives
an imported name a local spelling. A name containing a non-ASCII letter
can be written in double quotes, as in `use "Geometry.ℓ2" as space`.
Only a dotted series of identifier components denotes a reference.
The surrounding project must approve imports and resolve each name in
the specified environment. Never substitute the target or its challenge
as an imported proof.

An explicit `let`, implicit parameter, instance and assumption each bind
one argument in source order. Use `instance C(x)` for an unnamed instance
binder. The statement begins with `show`. Proof steps see the binders and
earlier claims, with no recursive access to the current claim.

* Write application as `f(x, y)`. Each argument is a judgment. The proof
  checker infers omitted implicit arguments and instance arguments.
* Write `(E : Set(X))` to check the coercion to the indicated type.
  A norm uses `‖x‖`. Multiplication, division and scalar multiplication
  (`•`) bind more tightly than addition and subtraction. Both groups
  associate to the left.
* Comparisons precede negation, then conjunction, disjunction and
  implication. Implication associates to the right. A quantifier extends
  through the entire following judgment. Line breaks after logical
  connectives and commas in argument lists can continue a statement.
* `take` and `assume` introduce one local object or hypothesis from the
  goal. `have h by f(x)` records the resulting fact. `use instance proof`
  supplies a local instance, subject to Lean's instance checks.
* `obtain x, h, k from e` eliminates a nested existential or conjunction
  left to right. The source is checked before any new names are visible.
  `by construction x, h, k` packages the fields in the written order.
* `first part` and `second part` introduce two subproofs of a conjunction.
  `cases e` introduces two subproofs under `case left h` and `case right k`.
  Each premise is visible only in its branch. Both branches must finish.
* `by contradiction h e` discharges a contradiction by applying the
  exclusion `h` to `e`. A direct `by f(x)` requires the resulting proposition
  to agree with the goal. No tactic bodies or admissions are allowed.

The [production pairs](grammar.toml) include a positive and negative
example for every new production. Typing, instance selection and proof
validity require the project's separate Lean checks.
