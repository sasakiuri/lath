# Manuscript graph v2

The [v1 manuscript grammar](grammar.toml) fixes the source language.
The graph specifies its lossless syntax, mathematical terms, dependencies
visible in source and proof structure. The [executable specification](../../tools/spec_mir.py)
shares that grammar with the [expression interpreter](../../tools/spec_mir_expr.py).
It is a public development control. A graph cannot establish Lean acceptance,
semantic correspondence, dependency closure or a verified result.

## Replay a snapshot

```python
from pathlib import Path
from tools.spec_mir import encode, export, validate

source = Path("examples/strict_bound.lath").read_bytes().decode("utf-8")
graph = export(source, unit="Examples.strict_bound")
validate(graph, source, unit="Examples.strict_bound")
data = encode(graph)
```

Use the package-qualified unit identity from the project snapshot. The
standalone default is `Main`. Supply the authoritative source bytes decoded
as strict UTF-8, retaining line endings. Only a complete `document` is a
manuscript. For syntax tests supply any other grammar production as the
second argument to `export` and third to `validate`. A fragment has no
implicit external bindings. Its mathematical projection can be partial.

## Envelope and identity

Canonical JSON uses UTF-8, sorted object keys, compact separators and no
trailing newline. Arrays are ordered. The schema is closed. Reject missing
or unknown fields and versions, wrong types, duplicate keys or IDs, broken
references, inconsistent source partitions, altered types or reordered edges.
Require exact canonical re-encoding when consuming bytes. Validate against
the original snapshot and requested production. Never select the input from
a graph submitted for comparison.

| Required field | Meaning |
| --- | --- |
| `format`, `version` | String `lath.mir`, integer 2 |
| `edgeVersion`, `grammar`, `catalog` | Each integer 1. These fix the roles below, the manuscript grammar and the [operation catalog](catalog.md). |
| `unit`, `revision`, `production` | Nonempty source identity, lowercase SHA-256 over all original bytes, grammar start symbol |
| `verified` | Boolean false in every export, including a complete local analysis |
| `tokens`, `syntax`, `nodes`, `edges`, `errors` | Arrays defined below |

The conditional field `extensions` records exactly the extensions in use.
Include `"realScalars": 1` for the [real scalar extension](real-scalars.md)
when using implicit scalar parameters, dotted claim names, absolute
value, maximum, real subtraction or division, or a real proof rule.
Use `"integerScalars": 1` for [integer types and natural subtraction](integers.md)
and `"rationalScalars": 1` for [rational types, fractions, cancellation
and inequality by ≠](rationals.md). Include `"directedEquality": 1` for
[single-occurrence substitution](directed-equality.md) when using the
reason form `replacement`. Tags can occur together. Omit the field when
none apply. Reject unknown or missing tags.

Address a node by unit, revision, production and ID. Within the graph the
ID alone is unique. The syntax root is `syntax`. Append slash-separated
zero-based child indices in grammar order. Anchor declaration items by
`decl:NAME` and displays by `display:NAME` in place of the item index.
Append `#2`, `#3`, etc. on duplicate anchors so even invalid inputs retain
distinct identities. Name resolution must still reject duplicates.

Semantic IDs prefix the syntax path with the node kind and a colon.
Use `expr` for expression records and `bind` for quantified binders.
Structure IDs prefix the slash-joined signature with `signature:`.
Treat IDs as opaque on the client. Trivia changes and local renaming preserve
paths. Inserting prose leaves anchored declarations stable. A renamed
declaration or changed child position may change IDs. Stable IDs across
revisions never authorize cache reuse or proof edits.

## Concrete syntax

* `tokens` partitions the entire file. Each record has a lexical `kind`,
  exact `text` and `span` of two half-open UTF-8 byte offsets. Include all
  spaces, tabs, comments and physical line endings. Concatenating token
  text must reproduce the original byte sequence.
* `syntax` is the ordered concrete tree in preorder. Each entry carries
  `id`, grammar or token `kind`, `span` and ordered `children` IDs.
  Leaves correspond to significant tokens. A virtual final newline has
  an empty span at EOF. Read trivia from the token partition, including
  leading and trailing material outside the root span.
* `errors` is empty for valid syntax. A rejected input retains its bytes,
  a single `invalid` syntax root spanning the file, and an error
  `syntax.invalid` or `syntax.depth`. A lexical failure preserves the
  remaining suffix as one `invalid` token. Do not fabricate mathematical
  nodes on this path. Finer recovery is a production parser responsibility.

## Abstract syntax and types

Each semantic record in `nodes` has `kind` and `id`. Every record except a
shared structure has an `origin` syntax ID and matching edge. Follow it to
the written range. Folded operators can originate on the operator and
right-hand segment. Follow operand edges for their complete source extent.

| Kind | Data and interpretation |
| --- | --- |
| `declaration` | Written `form`, `name`, `visibility`, `type` and `status`. A definition's type is its declared signature. A theorem, lemma or axiom has the role marker `Proof`. A conjecture has null type. None supplies checked evidence. |
| `binder` | `name`, `role`, `type`, `status`. Parameters, quantifiers, set elements, witnesses, premises, local facts, branch hypotheses and induction variables have separate identities. A written premise or fact carries its `proposition` expression ID. |
| `expression` | `op`, ordered `args` IDs, inferred `type`, required `expected` type or null, `status`. A reference has written `value` and lexical `ref` if found. A number retains its decimal `value`. An annotation carries its required type as `value`. A quantifier carries its `binder` ID. |
| `structure` | Exact `signature` array of operator, ordered input types and result type. A resolved catalog expression carries the same array. Quantifiers take the binder domain then the body type. The square operation fixes its exponent at natural 2. |
| `step` | Written action or finish `form`, `status`, and `side` for disjunction introduction or `op` for a calculation link. |
| `branch` | Zero-based `index` under a split. Each branch receives a separate scope. |
| `reason` | `form`, normalized `value` and `status`. Distinguish method, logic, scalar, replacement, automatic, application, explicit and unfinished reasons. The origin retains exact spelling. |
| `use` | Explicit proof reference `name` with lexical `status` bound or unknown. Library references require later resolution. |
| `paper` | `form` with decoded text, label, citation, bibliography key or reference name in `value`. |
| `module` | Module, import or export `form` with `name`. Local references and exports also have binding `status`. |

Resolve a signature only on unique consistent type constraints. Allow
`resolved`, `ambiguous`, `unknown` and `invalid` expression states. Only
resolved expressions have non-null inferred type. Multiple signature
choices may expose sorted `candidates`. Keep missing names unresolved
even with a known expected type. Preserve distinct set and predicate
signatures and every explicit cast. A lexical choice records the catalog
row requested from Lean. Elaboration must separately supply the exact
Core head, universes, implicit arguments and instance evidence.

## Edge version 1

Each edge has string `from`, `role` and `to`. Preserve the order and
multiplicity of occurrences within a role.

| Role | Source and target |
| --- | --- |
| `origin` | Semantic occurrence to syntax, hence to source span |
| `body`, `conclusion`, `proposition` | Definition to body, claim to proposition, evidence binder to its written proposition |
| `binds`, `refers` | Owner to new binder, reference occurrence to a lexical binder or declaration |
| `operand`, `structure` | Expression to ordered arguments, resolved operation or comparison step to selected signature |
| `step`, `branch`, `context` | Owner to actions and finishes, split to alternatives, step to in-scope binders before the step |
| `instantiates`, `witness` | Introduction to quantified binder, choice to the term in scope before introduction |
| `writtenGoal` | Finish to the applicable source goal or original induction family when identifiable |
| `left`, `right` | Comparison to endpoints. An omitted left side shares the previous right ID. |
| `reason`, `uses`, `expression` | Step to reason, explicit proof use occurrences, written mathematical arguments |
| `formula`, `target` | Display to formula, local paper reference or export to its unique source anchor |

Keep unresolved local references visible. Project-level visibility, external
citations and imports need the locked project. A written goal records the
source family before substitution. It cannot replace the obligation
checker. Steps and declarations remain unchecked or carry an explicit
problem. An unfinished reason remains open. Any generated derivation
requires its own versioned evidence linking the source step and premises
to checked declarations. Never infer that evidence from syntax.

## Compatibility

Continue to read [v1](../mir.md) only under its own version discriminator.
For migration obtain the original source, confirm its revision, reparse
under the shared grammar and match ordered declarations, parameter groups,
premises, quantifiers and proof steps. Validate types, names, bodies and
origins before translating a client selection. Reject missing or ambiguous
matches. Invalidating a selection is safer than guessing an offset from a
line number. A v1 dump alone lacks trivia and exact ranges. Never upgrade
it by changing its version or downgrade v2 by dropping unsupported nodes.
The original Lean endpoint still requires the separate typed importer.

Run `python3 tools/qualify.py run S02` for the public graph controls. The
suite compares the raw source partition, specific expected structures and
scope edges, malformed records and deterministic exports in fresh processes.
These checks supply development evidence only.
