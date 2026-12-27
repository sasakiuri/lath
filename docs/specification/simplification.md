# Simplify one equality

The Rust preview can suggest a calculation for a final `by ?reason`.
Start with the following manuscript in `Units.lath`.

```text
lemma removeUnits
  let x ∈ ℕ
  show (x + 0) * 1 = x
proof
  by ?reason
end
```

```sh
target/release/lath-preview simplify Units.lath removeUnits '?reason' --budget 1
target/release/lath-preview simplify Units.lath removeUnits '?reason' --budget 2 --json
```

With one step the proposed proof reads

```text
  have identity1 : x + 0 = x by add_zero x
  calculation
    (x + 0) * 1 = x * 1 by substitution using identity1 at occurrence 1
    = x by ?reason
```

The original statement is still `(x + 0) * 1 = x`. The remaining
obligation is `x * 1 = x`. Exit 1 keeps the document incomplete.
A second step removes the factor 1. See the [completed calculation](../milestones/Simplification.lath)
and [independent Lean proofs](../milestones/Simplification.lean).
The command never writes. Review the suggested proof before editing.

## Order and bounds

Apply the following four identities in the displayed direction to
subexpressions of one scalar domain, ℕ or ℝ.

| Reason | Equality | Library law |
| --- | --- | --- |
| Additive identity | \(a + 0 = a\) | `add_zero` |
| Additive identity | \(0 + a = a\) | `zero_add` |
| Multiplicative identity | \(a · 1 = a\) | `mul_one` |
| Multiplicative identity | \(1 · a = a\) | `one_mul` |

Visit the children of each sum or product from left to right before
considering their parent. Work on the left side of the equality first.
When it admits no further step, work on the right. Stop on identical
typed expressions. Every contraction removes a binary operation.
Expansion, commutation, multiplication by zero and unfolding are outside
this operation. In particular, `x * 0 = x` is left open.

Use the effective project or request search budget. Charge one unit
per contraction across both sides, with a maximum of 32 links and a
32 KiB bound on the encoded typed goal. The usual derivation space
limit also applies. Request a shorter prefix by lowering the budget
on the same original source. Zero returns the unchanged source.

Each law supplies a fresh local equality. The proposed calculation
uses [one selected occurrence](directed-equality.md) at a time. Read
the right-hand links backwards after the residual equality. For
`x + x = x + (x + 0)`, the right side contracts to `x + x`. The proof
therefore uses the reverse direction at **occurrence 2** of `x` in
`x + x`. Count occurrences again on each new expression.

## Service v2

```json
{"version":2,"id":1,"method":"simplify","params":{"unit":"Units.lath","source":"lemma removeUnits\n  let x ∈ ℕ\n  show (x + 0) * 1 = x\nproof\n  by ?reason\nend\n","declaration":"removeUnits","step":"?reason","budget":1}}
```

The [request and response schema](service.schema.json) uses the same
selector, revision and snapshot checks as [inspection](service.md).
Select a standalone final reason in a context of parameters and
hypotheses. A different proof shape or an unavailable local context
yields a diagnostic. The service accepts no proof text or proposed
chain in the request.

- `result.simplification.links` lists the contractions in discovery
  order. Each row gives the equality, method, library law, side and
  the directed substitution as written in the proof, including its
  zero-based path and one-based occurrence. `order` lists zero-based
  indices in calculation order. `goal` and `residual` have typed peers.
- `status` is `complete` if the selected calculation closes, `exhausted`
  at a work limit, `stuck` when no identity applies and `unchanged`
  for equal starting expressions. A limit or a remaining goal does
  not establish that a claim is false.
- `source` contains the proposed document. `diff` records the reviewed
  proof range or is null for no change. `applied` is always false.
  The two document reports and their statement comparison are
  available under `before` and `after`.
- For a partial calculation, `prefixAudits` contains separate checks
  of the completed portions with the original parameters and premises.
  The gap remains a hole. Neither side assumes its proof. Other open
  goals also keep the manuscript incomplete. Only the checked full
  manuscript with preserved statements and definitions, both kernel
  observations and the required dependency audits can return exit 0.
