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
