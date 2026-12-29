# Importing checked Lean declarations

The Linux Rust preview accepts a restricted, single-file Lean fragment.
Use `lean_import::inspect(source)` for an inert syntax and scope check.
Use `lean_import::import(&mut worker, source, unit)` to obtain the typed
record from a [pinned worker](../rust-worker.md). The input is an exact UTF-8
string and a nonempty unit identity. Neither entry point looks up a project,
builds a package or accepts a saved verification reply.

For example, the following proof uses the first of two equally typed premises.

```lean
import Mathlib.Data.Real.Basic

theorem t01Pick (P : Prop) (h k : P) : P := h
```

The record contains the source slice `h` and a checked proof body ending
in a bound variable at de Bruijn index 1. Changing the final word to `k`
leaves the checked type unchanged and selects index 0. A translator needs
both the statement and the evidence for the author's choice.

## Admitted source

Require exactly `import Mathlib.Data.Real.Basic` followed by one or more
top-level declarations. Use ordinary spaces, LF or CRLF, and optional
`--` line comments. Keep declarations at column one, with continuations
indented. Preserve binder groups and their visibility in order. Use ASCII names
beginning with a letter and continuing with letters, digits or underscores.
A name may be enclosed in `«»`. Reject shadowing, unescaped keywords,
unsupported combined tokens and unrecognized names. A declaration enters scope only after its body.
Qualified library references come from the fixed proof vocabulary in
[the input grammar](../../crates/lath/src/lean_import/syntax.rs).

| Form | Admitted structure |
| --- | --- |
| Definition | `def` or `noncomputable def`, name, at most one scalar parameter, declared result type, `:=` and a mathematical expression |
| Theorem or lemma | A simple or dotted name, ordered typed parameters (including implicit scalars in braces) and explicit hypotheses, a claim after `:`, and a proof after `:=` |
| Types and expressions | Natural, [integer](integers.md), [rational](rationals.md) and real numbers, propositions, unary functions, predicates and sets. Use mathematical operators, decimal integer literals, square, annotation, explicit embeddings, application, composition, comprehension, logic and scalar quantifiers. Lean determines types, precedence, instances and implicit arguments. |
| Explicit proof | An in-scope reference, an admitted proof term or application, or an inline `by exact` or `by rfl` |
| Block proof | After `by`, indent steps by two spaces. Optional `intro` and `refine ⟨witness, ?_⟩` precede the finish. A refinement placeholder must be discharged by the proof. |
| Local facts | A sequence of typed `have` statements with an admitted term or a nested calculation. A fact enters scope only after its evidence. |
| Squares | A bare `^ 2` or the natural exponent `^ (2 : ℕ)` is accepted. Preserve the latter through Lean elaboration to retain the power instance. Both read as the Lath square, which emits an explicit natural exponent. |
| Polynomial evidence | Finite applications of the equality, ring and natural cast laws used by [normalization](derivations.md#polynomial-identities). Require exact checked proof replay to recover the mathematical method. |
| Rational evidence | [Fixed calculations](rationals.md) with complete fraction proof terms or `div_self h` with a local nonzero premise. |
| Real scalar evidence | The [fixed real rules](real-scalars.md) in a fact or link, including `by rw [h]` with a local reference. Direct proof terms and `exact` may also use the closed rule patterns, including `div_mul_cancel₀ _ h` and `congrArg Rat.cast h`. |
| Directed equality | [One selected occurrence](directed-equality.md) in an equality. Accept `by rw (occs := .pos [2]) [h]` or the reverse form with `[← h]`. Require one positive ordinal and one local reference. |
| Disjunction | `apply Or.elim h` followed by exactly two `· intro name` lines with separately scoped facts and finishes |
| Finish | `exact`, `rfl`, or `calc` with one or more links indented two spaces farther. A later link may inherit its left endpoint with `_`. |
| Split | `rcases lt_or_eq_of_le h with hlt \| heq`, then two bullet branches with their own finish |
| Induction | `induction n with` on a local name, then `\| zero =>` and `\| succ k ih =>` with their own indented finishes. Inside the branches use the branch binders in place of the induction variable. |

The [strict bound](../../examples/strict_bound.lean),
[witness](../../examples/larger.lean), [split](../../examples/split_bound.lean),
[induction](../../examples/step_bound.lean) and
[dependent declarations](../../examples/successor.lean) are executable
examples. Admission checks the entire source before any worker submission.
Reject arbitrary commands, other imports, instances, user axioms, custom
syntax, attributes, execution directives, admissions and general tactics.
Comments never supply a proof or a command.

Source limits include 1 MiB of UTF-8, 32,768 tokens, 512 bytes per token,
256 declarations, 128 ASCII characters per name, 256 digits per numeral
and 256 names per binder group. The expression reader rejects nesting
depth 48 and above and limits each level to 256 parsing steps.

## Elaboration and isolation

Construct worker input only from grammar literals, bounded numerals,
allowlisted references and checked identifier spellings. Keep the order of
operators, parentheses, arguments, binders, declarations and proof steps.
Keep the original spellings and byte offsets, including identifier quotes,
spaces and line endings. Replace each byte of a line comment with one
space in the worker request and retain the exact unmodified source separately.
Validate a whole document before submitting a single protocol v2 request.
The adapter checks the ordered inventory and uses a fresh command state
over the approved environment for every request. No preceding document
can supply a declaration. The [protocol](../protocol.md#lean-adapter)
requires complete checked Core graphs for types, proofs and definition
bodies, including universe levels, binder indices, implicit arguments,
selected instances, dependencies, axiom sets and generated auxiliaries.
The importer requests the [full dependency graph](audit.md) with
`closure` version 1 and retains it with the checked declarations.

The worker and the installed toolchain remain trusted. A process boundary
and a command filter cannot sandbox unrestricted Lean. A declaration can
pass syntax inspection and fail either elaboration or the declaration
audit. For example, the pinned compiler may generate additional executable
declarations for an ordinary data-valued `def`. An unaccounted declaration
fails the audit. The importer never changes that source to a
`noncomputable def` to obtain acceptance.

## Typed local facts

The importer checks a `have` in two stages. It reads its type and
evidence in the preceding scope, then introduces its name for later
steps of this branch. A term can use a previous local proof. A nested
`by` block here admits only the indented calculation grammar. An
unsupported tactic anywhere stops submission of the whole document.

```lean
theorem withCalculation (a b c : ℕ) (h : a = b) (k : a = c) : b = c := by
  have rev : b = a := Eq.symm h
  calc
    b = a := rev
    _ = c := k
```

The [Lean examples](../milestones/LocalFacts.lean) also use `exact rev`
and a calculation inside a local proof. The [Lath examples](../milestones/LocalFacts.lath)
keep the fact and each subsequent use in order. The [reading](readings.md)
associates their source ranges with the checked binder and proof operands.
The same identifier can be used again in another declaration or a
separate branch. It cannot escape its original scope.

## Reading the record

Every version 1 report retains `source`, its exact SHA-256 `revision`,
`unit`, `environment`, `diagnostics` and `verified: false`. The environment
binds the protocol, Lean pin, Mathlib revision and SHA-256 digests of the
manifest and both adapter sources. Keep this evidence with the pinned
environment. Never infer permission to run other inputs from a digest.

* `unsupported` means inspection failed before submission. The diagnostic
  includes the offending range or the location of a missing token. There
  is no partial declaration list or stale evidence.
* `rejected` means the worker rejected the source or the audit. Preserve the
  failed response and map diagnostics back to the input.
* `unavailable` means complete trustworthy evidence could not be obtained,
  for example after a closed connection. A previous reply cannot fill the gap.
* `imported` records an accepted original endpoint. It supplies no verdict
  on a later reconstruction, conversion fidelity, or release certification.

A successful inspection returns the ordered `declarations` array. Each
entry includes `kind`, `name`, exact declaration `source` and `span`,
`typeSpan` for the result or claim after the header colon, and `body` with
`bodySpan` for the original expression or proof following `:=`. Ordered
`provenance` entries retain the kind, span and source of the definition
body or explicit proof instructions. Keep each case marker and calculation
link. All ranges are half-open UTF-8 byte offsets into the full source.
The last significant token ends each range. Embedded comments and line
endings remain in the enclosing slice.

A submitted report also has `mapping` entries pairing original and generated
token spans, in order. When available, `evidence` contains the exact
worker `request` and `result`. Inspect these alongside the original source
record. The Lean `lemma` form has kernel kind `theorem`.

## Public controls

After provisioning the pinned backend, run
`python3 -m unittest -v tests.qualification_import`. The Python suite checks
the exact Rust test and fixture inventory. The live tests examine the
proofs, their selected local premises, source locations and environment
identities. They run the unsupported trials between two accepted
requests to the same worker. Consecutive request IDs establish that no
intervening command reached the adapter. They also test a false proof,
an unexpected declaration, recovery and an unavailable worker. Use
`python3 tools/qualify.py run T01` for the registered evidence report.
