# Explicit arguments in library declarations

In a dependent proof, an application such as `f(x)` can involve a space,
a scalar field, operations on both and a proof that they are compatible.
Use the `explicit arguments` form of a [library module](library-proofs.md)
to write every argument in order. Nothing is inferred at an application.
This form is useful for studying imported evidence, including proofs
whose implicit choices cannot be recovered from the usual notation.

The shared [grammar](grammar.toml) calls the form `explicitModule`.
It is a preview extension for separately provisioned libraries.
Ordinary scalar resolution reports `module.environment`. A complete
syntax tree gives no verification status.

## Preserve a module with only imports

An umbrella module can collect dependencies without declaring any names.
End its ordered list of imports with `imports only`, as in
[ImportsOnly.lath](../../tests/formal/ImportsOnly.lath). A truncated
header remains an error. This form has no aliases or declaration bodies.
It emits only the [Lean imports](../../tests/formal/ImportsOnly.lean).
It uses MIR v3 with `extensions.explicitImports = 1`, an origin spanning
the entire header and empty term, level and declaration arrays. Require
a zero declaration count in the independent module inventory. Include
the module in the fresh build and compare its imported modules in order.

## A function that fixes every element

[Explicit.lath](../../tests/formal/Explicit.lath) defines the identity
at any universe and proves that each element is fixed.

```text
module Examples.Explicit
import Mathlib
explicit arguments

use Eq as Equal
use Eq.refl as reflexive

define identity as "Examples.identity"{u}
  type ∀ (implicit X : Sort{u}), ∀ (x : X), X
  value (implicit X : Sort{u}) ↦ (x : X) ↦ x
end

theorem fixed as "Examples.fixed"{u}
  abbreviate same(X, x) = Equal{u}(X, identity{u}(X, x), x)
  show ∀ (implicit X : Sort{u}), ∀ (x : X), same(X, x)
proof
  by (implicit X : Sort{u}) ↦ (x : X) ↦ reflexive{u}(X, x)
end
```

In `same(X, x)`, equality takes its type first. The remaining arguments
are the two objects being compared. The proof uses reflexivity after
unfolding the identity. Omitting `X` in either application changes the
argument order and fails typing. Renaming the proof binder `x` to
`y` but retaining the reference to `x` fails scope checking. The earlier
`x` in the statement has gone out of scope.

## A family with one constructor

[Family.lath](../../tests/formal/Family.lath) represents two coordinates
of one type. The number after `parameters` counts leading parameters
shared by the family and its constructor.

```text
family Point as "Examples.Point" parameters 1
  type ∀ (A : Type), Type
  constructor pair
  type ∀ (A : Type), ∀ (x : A), ∀ (y : A), Point(A)
  recursor eliminate
end
```

The family name enters scope at `constructor`. The aliases `pair` and
`eliminate` become available after `end`. They designate
`Examples.Point.mk` and `Examples.Point.rec`. For instance, the first
coordinate of `pair(Natural, x, 0)` is `x`. Changing the projection from
field 0 to field 1 leaves the expression well scoped but invalidates
that proof.

Each declaration supports one family with one constructor. All leading
binders are parameters. The constructor must return the declared family
at those parameters. Lean checks the inductive declaration and generates
its own elimination rule. A manuscript cannot supply its rule or turn off
positivity checking. Projections, auxiliary definitions, proofs and any
derived eliminators must still have bodies in the manuscript. This form
does not install structure notation.

[Box.lath](../../tests/formal/Box.lath) and its
[Lean counterpart](../../tests/formal/Box.lean) store an element of
`A : Type v`. Write `family Box as "Examples.Box"{v} parameters 1`.
The universe list binds `v` in both signatures, separately from the one
term parameter `A`. Supply the family levels in order at every use of
`Box` and its constructor. The supported recursor takes the universe of
the motive first and then the family levels. The observer compares the
parameter lists again on the checked declarations.

## Reading and writing terms

* A declaration gives its local name and the full external name after
  `as`. Use a previous declaration by its local name. Imported names
  come from `use` lines. Names in quotes denote identifiers only.
  Numeric components such as the zero in a private name are distinct
  from ordinary identifier components.
* Put universe parameters after the external name. Put universe arguments
  after a reference. Levels are natural numbers, parameters, successors
  `higher(u)`, maxima `max(u, v)` and dependent maxima
  `dependentMax(u, v)`. The last is zero when `v` is zero and otherwise
  equals the maximum. `Prop` means `Sort{0}`, `Type` means `Sort{1}`.
* `∀ (x : A), B` is a dependent function type. Its inhabitants have the
  form `(x : A) ↦ b`. In both forms, `x` is in scope in the body only.
  Record implicit, strict implicit and instance parameters with
  `implicit`, `strict` and `instance` inside the parentheses. Supply
  all arguments at a use, including every instance. A local spelling
  can carry an external binder name, as in `(alpha as "α" : A)`.
* Parenthesize a complex function before applying it. `f(x, y)` and
  `f(x)(y)` are successive applications in that order. Numerals here
  are naturals. Any cast or other interpretation needs its own
  explicit function. `project(Pair, 1, p)` selects the second field
  of the named structure using a zero-based index.
* A quoted literal in expression position has type `String` in Lean.
  The text is data, including spaces, Unicode, comment markers and names.
  Escape a double quote with `\"` and a backslash with `\\`. The existing
  `TEXT` grammar excludes line breaks and other ASCII control characters
  below U+0020. A reader encountering one of those values rejects it.
  The string `"123"` and the natural number `123` are different terms.
* `let x : A = a in b` allows dependent use of a local definition.
  `have h : P = p in b` records a nondependent local binding. Neither
  name is available in its type or its value.
* An `abbreviate` line gives a shorter spelling to a repeated term,
  scoped to the current declaration from that point on. Its parameters
  stand for distinct surrounding variables at each use. The body may
  refer to imports, earlier declarations, its parameters and previous
  abbreviations. Expansion respects binding and introduces no new
  mathematical assumption or library constant.
* Definition metadata records unfolding priority (`unfolding` and a
  natural number), `abbreviation` or `opaque`. Reduction status,
  `protected`, `simplify` and `instance` with a priority describe the
  external interface. These annotations cannot supply a value or a proof.

A definition must provide its type and value. A theorem must provide
its statement and a proof term. The language has no field for raw
commands, tactics, saved proof objects, or evidence from another run.
Check each result in the configured project with an independent original
statement, a complete declaration inventory and transitive axiom checks.

## Import a typed proof

The [manuscript reader](../../tools/formal_import.py) takes a complete
[declaration inventory](../formal-builds.md#inspect-all-declarations-including-private-helpers)
from Lean. It checks lexical closure before assigning names. It orders
local declarations by their dependencies, includes the displayed type as
a comment and writes the actual type with all arguments underneath.
A repeated expression with free variables becomes a local abbreviation
whose parameters stand for those variables, from outermost to innermost.
Two uses under different binders get different actual arguments.

The reader handles total definitions, theorems and the single-constructor
families above. It orders a family and its two generated names as a unit
before their users, then recovers the remaining declarations separately.
The independent observer compares the type and ordered rules of each
regenerated recursor. For an isolated,
self-recursive evaluation companion named `_unsafe_rec`, it requires
the same type and universe parameters as the total function. It writes
the equation with recursive calls to that total function, and marks
the change with a comment. It refuses any dependency on such a companion
from another declaration. Reject other partial declarations, unsafe
declarations, cycles and unsupported constructs. Preserve the original
file separately. The source is a draft until independently checked at
both endpoints.

Run `python3 -m unittest -v tests.test_formal_import` for the name,
sharing and negative controls.

## Generate a pending project module

```sh
cargo build --locked --offline --release --bin lath-preview
target/release/lath-preview explicit-arguments < tests/formal/Explicit.lath
```

The compiler shares the manuscript parser, lossless syntax, original byte
ranges and MIR scope machinery. This extension has a compact, standalone
`lath.mir.explicitArguments` v1 view for theorems and definitions. A module
containing a family uses v2 with `extensions.explicitFamilies = 1` for
monomorphic families and `2` if any family has universe parameters. Each
family row contains the ordered levels, type, constructor signature and
term parameter count. Imports-only units use v3. A module containing
string data uses v4 with `extensions.explicitStrings = 1` and preserves
the family extension when needed. Its `["string", value]` row carries
the decoded text, with the origin on the quoted source literal. The
adapter constructs a Lean `Literal.strVal` directly. A quoted external
identifier in a header or binder alone does not change the version.
The `families` array gives its declaration index and all three generated
names with the corresponding byte ranges. Expand these names in order
when checking the emitted inventory. The unit and revision identify the
original manuscript. The header range identifies the imports and aliases.
The two origin arrays give a representative source range for each
distinct expression and each ordered declaration. Expressions may be
shared, so that range is unsuitable for a global text replacement.
The view retains all universe arguments, bound-variable indices,
projection indices, local dependencies, declaration metadata and both
roots of each declaration. A scalar MIR client must decline this view.

The output is an inert candidate with `verified: false`. The
[fixed Lean adapter](../../backends/lean/formal/Arguments.lean.in)
constructs closed terms from compiler data and submits them through
Lean's checked declaration interface. The adapter contains no tactic
search, file reader or callback into the source project. Imported
modules must already be approved and available at the project's pin.
The only manuscript-dependent parts of the generated Lean are the
quoted module paths and one escaped data literal. Check the exact
adapter, the data, both endpoints and the project inventory separately.

Invalid syntax, unknown names, a recursive proof, a non-variable
abbreviation argument, an unused abbreviation or a duplicate binding
rejects the whole module. An abbreviation's use cannot capture a name
from its caller. At most 256 simultaneous local variables, 128 syntax
levels and 8 MiB of UTF-8 input are supported. Renaming and the number
of distinct terms also have independent resource bounds. Exhaustion
returns a diagnostic with no partially emitted proof.
