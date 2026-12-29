# Typed theorem retrieval

The [Rust index](../../crates/lath/src/search.rs) suggests a single
application for a [source obligation](lowering.md). Every report keeps
`verified` false. Even a candidate with no missing facts requires proof
construction, Lean replay, independent comparison and a dependency audit.
The index cannot change the manuscript, introduce an axiom or close a hole.

## Reproduce a query

Build the development probe and submit one or more independent snapshots.
Each request supplies exactly the source text, unit identity and work
budget. The probe accepts no external obligations, signatures or evidence.

```sh
cargo build --release --locked --offline
target/release/lath-preview search-batch <<'JSON'
[{"unit":"Demo","source":"lemma chain\nlet x, y, z ∈ ℝ\nassume xy : x ≤ y\nshow x ≤ z\nproof\nby ?link\nend\n","budget":512}]
JSON
python3 tools/qualify.py run N01
```

In this example `le_trans` binds its intermediate argument to `y`.
The first prerequisite points to the identity of `xy`. The second has
null evidence and `y ≤ z` remains missing. Neither the existence of a
candidate nor failure to find one determines the truth of `x ≤ z`.

## Look up a polymorphic library goal

`lath-preview library-search` takes one JSON object on standard input on
the provisioned Linux x86-64 development checkout. Use a library
manuscript with a direct `by ?name` in each proof. For example, search
the four declarations in [Lookup.lath](../milestones/Lookup.lath).

```sh
python3 - <<'PY' | target/release/lath-preview library-search
import json
from pathlib import Path

print(json.dumps({
    "mathlib": "c44e0c8ee63ca166450922a373c7409c5d26b00b",
    "source": Path("docs/milestones/Lookup.lath").read_text(),
    "budget": 4
}))
PY
```

The budget counts index rows per goal in the order below. A zero
budget inspects no rows. The response includes the index and a goal
for every declaration, with `exhausted` true when the budget truncated
the search. An empty candidate list is a valid response.

| Declaration | Conclusion | Required explicit import |
| --- | --- | --- |
| `Function.mt` | `¬a` | `Mathlib.Logic.Basic` |
| `Set.mem_of_mem_of_subset` | `x ∈ t` | `Mathlib.Data.Set.Basic` |
| `inv_unique` | `y = z` | `Mathlib.Algebra.Group.Basic` |
| `mul_left_comm` | `a * (b * c) = b * (a * c)` | `Mathlib.Algebra.Group.Basic` |

The compiler admits only these imports and the local alias for `Set`
in a search. It sends the generated propositions to a fresh
[Lean process](../../backends/lean/Library.lean) with all three modules
pinned. No proof from another query is in scope. The process reads
the theorem types, binder kinds, level parameters and declaration
ranges from the imported environment. Each source path and SHA-256
identifies a checked Mathlib file. Locations use zero-based lines and
UTF-16 columns. `selection` covers the name within `range`. A stale
Mathlib revision, changed source or unapproved compiled dependency
prevents results. No network access or Lake build is required.

Lean first matches the head constant of the conclusion, then attempts
application to the typed goal, checks the selected instances and tries
local assumptions for proof arguments. This distinguishes membership
from an equality interpreted as a predicate. Complete matches come
first. Each group keeps the index order. The `lath.library-search`
version 1 response includes the following details.

- `goals` identifies each declaration and hole in the accompanying
  MIR. Each context entry records its argument and optional binder.
- Each candidate has universe arguments, ordered substitutions,
  local context indices when available and the indices of unmet
  arguments in `remaining`. All indices start at zero.
- `metaChecked` requires a complete term with the expected type.
  `verified` stays false. A citation still needs author selection,
  export, Lean replay and comparison against the intended proposition.

The limits are 32 goals, 65,536 source bytes and a budget from 0 to
4096. The interface accepts no Lean source or caller-supplied index.

## Insert a citation and replay it

When every operand has a source binder and Lean finds no unresolved
premises, a candidate can include an `offer`. Inspect its theorem,
universe arguments, instance, substitutions and reason before selecting
the offer ID. The ID includes the source revision, hole, budget and
pinned environment. A partial match has no offer.

To try the four public examples, run this script from the checkout.
The example explicitly selects the intended theorem for each hole.
The query and the selection both travel over standard input.

```python
import json
from pathlib import Path
from subprocess import check_output

def run(command, request):
    data = json.dumps(request).encode()
    return json.loads(check_output(
        ["target/release/lath-preview", command], input=data))

query = {
    "mathlib": "c44e0c8ee63ca166450922a373c7409c5d26b00b",
    "source": Path("docs/milestones/Lookup.lath").read_text(),
    "budget": 4,
}
search = run("library-search", query)
wanted = ["Function.mt", "Set.mem_of_mem_of_subset", "mul_left_comm", "inv_unique"]
choices = []
for goal, name in zip(search["goals"], wanted, strict=True):
    [match] = [c for c in goal["candidates"] if c["name"] == name]
    choices.append(match["offer"]["id"])
result = run("library-cite", {
    "query": query, "revision": search["mir"]["revision"], "choices": choices,
})
print(result["source"])
```

`library-cite` requires one current choice per query in the submitted
document. It recomputes the offers, adds fresh aliases, substitutes
only the hole tokens and returns the updated text without writing any
file. It rejects a stale revision, a duplicate choice, an unoffered
application or any dependency that cannot be represented. In particular
the dependent codomain of `congr_arg_heq` is outside this index.

The `lath.library-cite` version 1 reply carries the original revision,
the proposed `source`, its `mir` and Lean `emission`, the `recovered`
manuscript and the `applied` and `replayed` applications. The reverse
reader must reproduce the same Lean bytes. A fresh Lean environment
checks the emitted theorems using the exact imports in the output.
It compares each original proposition and exported theorem, including
universe parameters and binder annotations. It erases the fresh macro
scope on generated arrow binders. The resolved constant, universe
arguments and indices of all local operands must match the selected
application. This checks the proposed citations. The normal verification
and dependency audit remain separate, and `verified` stays false.

## Pinned signatures

The embedded [catalog](theorem-index.json) has format `lath.index`,
version 1. Each row has a Lean name, a typed conclusion and ordered
prerequisites. The 46 specializations cover equality, order, arithmetic,
set inclusion and propositional connectives. Arrays follow the
[obligation encoding](lowering.md) with one extra form
`["var", type, name]` for a schematic variable. Every occurrence of a
variable within a row has the same type. The outer operation of the
conclusion fixes the lookup key. For example `["≤","ℕ","ℕ","Prop"]`
and `["≤","ℝ","ℝ","Prop"]` occupy separate buckets.

Rust validates the pinned Lean toolchain and Mathlib revision against the
embedded toolchain file and Lake manifest. It checks the declared
operators and types against the resolver's shared signature table.
[Lean extraction](../../tests/IndexSignatures.lean) and the
[comparison test](../../tests/index_signatures.py) separately check the
specializations against the provisioned library. A declaration identity
includes its catalog digest and zero-based row position. Recheck the
catalog and invalidate old results on any pin or catalog change.

## Retrieval rules

1. Resolve the exact manuscript and take each step's typed goal and
   available premises. Preserve the written reason, step, context and
   argument identities. Report source holes in `openHoles`. Any other
   source diagnostic prevents retrieval across this snapshot. An
   unfinished local fact cannot enter the premise table. Until proof
   replay can supply verified evidence, move prior declarations and
   intermediate claims to `deferredPremises`, keyed by their original
   IDs. Do the same for case assumptions and existential properties
   derived from a deferred claim. Keep actual hypotheses, discharged
   branch contexts and induction hypotheses local to their step. Only
   the remaining `premises` may supply candidates or ground substitutions.
2. Index each available fact at its exact type. Also expose conclusions
   reached by peeling at most eight leading implications or universal
   quantifiers. Each implication contributes its antecedent in order.
   Specialize a universal only when its body contains no other quantifier.
   The metavariable key is its MIR binder ID. Keep nested quantified
   facts available for exact comparison up to renaming of bound variables.
3. Select rules by the goal's operation and ordered input and result
   types. Match every operand recursively. Require a repeated variable to
   have the same typed value up to bound names. Keep free IDs, numeral
   spellings, operator order and explicit casts. This lookup makes no
   implicit coercions, definition expansions or algebraic rewrites.
4. For a variable absent from the conclusion, try each compatible
   available fact against each prerequisite. Retain a substitution only
   when this one match binds all remaining variables. For example either
   edge may supply the intermediate term of transitivity. Deduplicate
   identical substitutions within the rule. Never invent a witness.
5. Instantiate every prerequisite. Select the first matching premise in
   ascending UTF-8 ID order. Retain repeated prerequisites and every
   unsupported occurrence. A missing premise remains in the candidate
   even if another proposed rule might later supply it.

## Reports and limits

Reports follow request order. Each includes the unit, SHA-256 `revision`
of the original UTF-8 source, `lean` and `mathlib` pins and SHA-256 `index`
of the catalog bytes. A goal contains the original obligation plus
`budget`, `work`, `diagnostics` and `candidates`. Candidate fields are
as follows.

| Field | Meaning |
| --- | --- |
| `kind`, `name`, `id` | A `local` premise has its MIR ID and source name. A `theorem` has its Lean name and ID `theorem:NAME:POSITION`. |
| `substitutions` | Map from variable name or quantified binder identity to a concrete typed term |
| `prerequisites` | Fully instantiated premises, in application order |
| `evidence` | Parallel array of matching local IDs or null where unavailable |
| `missing` | Ordered subsequence of prerequisites with null evidence |
| `rank` | One-based position after ordering the entire result |

Order by ascending missing count, locals first, ascending prerequisite
count, name, ID, then the compact UTF-8 JSON of the substitutions with
sorted keys. Preserve order for ties. The [public tests](../../tests/qualification_search.py)
compare the full report bytes from three fresh processes and independently
specify applications for 50 distinct typed goals.

Use an integer budget from 0 to 4096 per step. The project default is
512. Charge one unit for lookup, one for each selected conclusion tested,
one per compatible fact tested for grounding or evidence and one per
attempt to materialize a fully bound substitution, including duplicates.
A zero budget disables retrieval. A separate per-document limit charges
16 MiB of compact candidate JSON before ranks are attached. The parser
and resolver also enforce their own limits.

An empty completed search gives `search.no_match`. Insufficient work gives
`search.exhausted` and exceeding the candidate space limit gives
`search.limit`. Both limits discard the affected step's partial list.
Keep that obligation open with its consumed work and diagnostic.
