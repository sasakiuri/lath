# Mathematical IR v1

The [v2 manuscript graph](specification/mir.md) defines the lossless target and migration rules. This page documents the Python reference export. Check the version before reading either representation.

```sh
python3 -m lath ir examples/semantic/larger.lath
python3 -m lath ir examples/successor.lath
python3 -m lath ir examples/successor.lean
python3 -m lath ir examples/successor.lath --budget 0
```

Both restricted parsers feed the same read-only export. In Python, pass a parsed
`Document` and its exact original text to `lath.mir.export(doc, source, budget=512)`.
The exporter calls `check.analyze` once, including bounded local completion.
It never invokes Lean. Every export has `verified: false`. Use
[`verify --against`](spec.md#4-scope-of-conversion-and-verification) to check a
manuscript against its original claim and audit the Lean proof.

## Reading a document

Check `format == "lath.mir"` and `version == 1` before consuming the result.
A change to the meaning or required shape of a field requires a new version.
Readers can ignore additional optional fields. The SHA-256 `revision` identifies
the UTF-8 source. Lines start at one. A wrapped Lean header uses its first
line, and derived branch binders use the split line. The current parser retains
no finer positions for those binders.

The `declarations` array follows source order. Each entry has a `kind`, `id`
(the global name) and `line`.

- A `definition` records its real `parameter` and typed `body`. A function call
  references an earlier definition by ID. The body keeps those calls intact.
- A `theorem` has a `statement` and `proof`. Read the statement in order.
  Universally bind the `parameters`, require the `assumptions` as implications,
  apply the explicit `quantifiers` from left to right, then assert the `goal`.
  Each assumption's `type` is its proposition. A quantifier has `op` equal to
  `∀` or `∃`. The `dependencies` list records references to previous theorems
  reported by the local analyzer.

Binder IDs use their declaration, optional branch label and one-based position
within a group. In `larger`, `larger.q1` binds the arbitrary real and
`larger.q2` binds the existential witness. The conclusion is encoded as

```json
{
  "op": "<",
  "type": "Prop",
  "left": {"op": "bound", "ref": "larger.q1", "type": "ℝ"},
  "right": {"op": "bound", "ref": "larger.q2", "type": "ℝ"}
}
```

The suffixes `p`, `h`, `q` and `s` denote parameters, assumptions, explicit
quantifiers and proof steps. IDs survive local renaming and line movement.
Inserting or moving a binder or step can change IDs. Use the revision when
addressing a document after edits.

| Node `op` | Contents |
| --- | --- |
| `bound` | `ref` to a variable in scope |
| `number` | a canonical decimal string in `value` |
| `call` | global `ref` and one real argument in `args` |
| `cast` | one natural argument in `args`, result of type `ℝ` |
| `+`, `*`, `^` | two ordered `args`, with natural exponent 2 for a square |
| `=`, `≤`, `<` | `left` and `right` endpoints, result of type `Prop` |

Types are the expected mathematical types in the supported fragment.
`syntax_expr(expr(text))` is a separate projection of the unbound term AST
for parser comparisons. It contains only `op` and applicable `value` and
`args` fields and preserves operator grouping.

## Proof provenance

`proof.actions` links each introduction or witness choice to a quantifier.
A choice records its `witness` over variables already available. The parser
expands earlier witness abbreviations. The optional `split` points to the
eliminated assumption or induction variable. Each entry of `branches` contains
only the additional parameters and assumptions for that branch, the resulting
goal after substitution, and the ordered steps. An ordinary proof has one
unlabelled branch. Induction removes its target from both branch contexts.

A step records the local `goal` after unfolding, an optional `writtenGoal`
before unfolding, and the normalized `reason`. A `since` premise has its own
`premiseLine` and must itself be proved. If present, `term` is explicit or
generated proof source and `refs` lists local binders mentioned in it in lexical
order. A term can still fail checking. The `inferences` array projects the analyzer's trace
in derivation order with typed goals, premises, substitutions and the source
line of the requesting step. Direct references may have no trace. Rule names,
evidence and structure descriptions come from local rules.

The optional `method` string identifies a mathematical method requested by the
author. It constrains the final inference. The search can use other rules to
establish its premises. Use the presence of `method` to distinguish a named
method from an explicit reference with the same spelling.

| Lath source | `reason` | `method` | `search` |
| --- | --- | --- | --- |
| `by adding one` | `adding one` | `adding one` | Present |
| `by automatic reasoning` or a prose conclusion | `auto` | Absent | Present |
| `by hab` | `hab` | Absent | Absent |
| `by Lean lt_add_one x` | `lt_add_one x` | Absent | Absent |

The first step of `bump_larger` in [successor.lath](../examples/successor.lath)
includes these fields after a successful local search.

```json
{
  "id": "bump_larger.s1",
  "reason": "adding one",
  "method": "adding one",
  "term": "lt_add_one x",
  "refs": ["bump_larger.p1"]
}
```

The paired Lean input supplies the same `term` directly. Its `reason` is
`lt_add_one x` and it has no `method` or `search`. For the Lath input,
`search` records `status`, `work`, `budget` and `failure`. With `--budget 0`
the step retains its `method`, reports `budget_exhausted` and omits `term`
and `refs`.

`obligations` links holes and unsuccessful searches to their step IDs, lines
and statuses. Follow `ref` to recover the exact goal and branch context. A
budget limit leaves the truth of the goal open. Other proof failures such as
an invalid reason appear in `diagnostics` and clear `localChecksPassed`.
Malformed scopes, ambiguous types and invalid quantifier actions fail export
with a positioned error. A definition parameter or branch name that shadows
a visible definition is rejected to avoid capture.

## Comparison and limits

`alpha_equivalent(left, right)` compares two `Claim` values by binder position,
ignoring local spellings, theorem names and source lines. It preserves binder
groups, types, order, relations and global function names. It expects the
same definition environment on both sides. The repair and verification paths
still compare full ordered claims and definition bodies, including names.

This is a projection of the current parser and local analyzer. The conversion
path still emits Lean from the shared document. Tests materialize the Lath
proofs before comparing paired sources without their positions. Serialized
MIR is never accepted as proof input.
Some fields in the analyzer still use canonical strings, so the exporter
reparses term endpoints with the bounded expression parser. Lean elaboration
is responsible for implicit arguments, type class instances, universe levels,
kernel proof terms and axiom dependencies. Those require a separate backend
result. Version 1 has no constructors for dependent functions, arbitrary
lambdas, open term variables, modules or namespaces.

```sh
python3 -m unittest -v tests.test_mir
```
