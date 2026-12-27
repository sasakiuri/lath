# Substitution at one occurrence

Given `h : x = y`, change just the second `x` in a sum.

```text
lemma changeSecond
  let x, y ∈ ℕ
  assume h : x = y
  show x + x = x + y
proof
  by substitution using h at occurrence 2
end
```

To change the first summand, write `y + x` on the right and select
`at occurrence 1`. To use the same premise backwards, prove
`y + y = y + x` by `substitution using h in reverse at occurrence 2`.
The [Lath examples](../milestones/DirectedEquality.lath) and
[Lean statements and proofs](../milestones/DirectedEquality.lean)
also show a local fact and a calculation with two different premises.

## Selection

The named equality must already be available in the current proof.
Use natural or real variables, numerals, sums and products of one type.
A local fact can provide the equality after its proof has been supplied.
The operation applies to an equality goal, a local fact or a calculation
link. The two ends of the premise must differ.

1. Choose the source and destination terms from the stated direction.
2. In the left side of the current equality, count matching subterms
   from left to right starting at 1. Match types and resolved variable
   identities before unfolding. A matching compound term counts once.
   The right side never participates in this count.
3. If there is just one match the author may omit `at occurrence 1`.
   Otherwise give the position as a positive decimal without leading
   zeros. A missing choice among several sites gives
   `proof.replacement_ambiguous`. An absent match or bad index gives
   `proof.replacement_occurrence`.
4. Change exactly that site. Preserve all other operands and compare
   the entire result to the written right side. A mismatch gives
   `proof.replacement_result`. Count again in each subsequent link.

Substitution does not descend through a binder or introduce a fresh
variable. Shadowing, out-of-scope references, a domain change and
a mismatch between the written expression and the current obligation
prevent a pass. The existing real [`substitution h`](real-scalars.md)
form retains its previous meaning.

## Inspection and replay

```sh
p=docs/milestones/DirectedEquality.lath
target/release/lath-preview inspect "$p" changeSecond s1 --json
target/release/lath-preview roundtrip "$p" --json
target/release/lath-preview roundtrip docs/milestones/DirectedEquality.lean --json
```

In the step view, `result.replacement` gives the name and ID of the
premise, its name span and proposition, the direction, domain, matched
text and span, ordinal, number of matches and both expressions. Spans
are half-open UTF-8 byte offsets from the start of the source file.
The zero-based operand path `[1]` selects the right summand. The path
`[0, 1]` selects the right factor of the left summand in `x * x + x`.

In [MIR v2](mir.md), the `replacement` reason has a single `uses` edge.
The occurrence numeral is part of the selector. The typed obligation
records the use ID, premise ID, expression ID, selected site, ordered
endpoints and result under `replacement`. The compiler resolves this
again before emitting a proof. Inspection alone has no proof credit.

On Lean 4.19 the example emits `by rw (occs := .pos [2]) [h]` with the
local name escaped. The reverse form uses `[← h]`. The importer accepts
one positive position and one in-scope local name in this configuration.
A second rule, extra tactic or location clause is outside this form.
A conversion must preserve the statement, proof operands, instances
and axiom audit across fresh checks of both endpoints.
