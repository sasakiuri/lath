# Finding and checking a reason

## From a paper proof to a proof step

> Since x ≤ y and y < z, transitivity gives x < z.

```text
theorem joinBounds
  let x, y, z ∈ ℝ
  assume lower : x ≤ y
  assume upper : y < z
  show x < z
proof
  calculation
    x < z  by ?join
end
```

Save the text as `join.lath` and run
`python3 -m lath search join.lath joinBounds '?join'`.
The goal determines the endpoints `x` and `z`. The two assumptions
`lower` and `upper` meet at `y`. Search proposes transitivity and identifies
the precise Lean application in the first entry of `candidates`.

```json
{
  "reference": "lt_of_le_of_lt lower upper",
  "type": "x < z",
  "origin": "Mathlib.Order.Defs.PartialOrder",
  "remaining": [],
  "premises": ["x ≤ y", "y < z"],
  "bindings": {"a": "x", "c": "z", "b": "y"},
  "evidence": ["lower", "upper"],
  "verified": false,
  "meaning": "Compose the comparisons through their shared endpoint.",
  "method": "transitivity"
}
```

Removing the assumption `upper` leaves the premise `y < z` unresolved.
The search result includes the template `lt_of_le_of_lt lower ?p2` with
`remaining` equal to `["y < z"]`. Such templates describe missing evidence.
The editable manuscript uses a named hole for the entire reason until the
arguments are available. An explicit application with arguments of the wrong
type gets `proof.unknown_reason`. A well-typed application proving a different
relation gets `proof.reason_type_mismatch`.

With both original assumptions, try the candidate without changing the file.

```sh
python3 -m lath try join.lath joinBounds s1 'x < z  by transitivity'
```

Only a successful verification of the unchanged statement with no unresolved
obligations or unapproved axioms makes the proposed repair valid. An empty
`remaining` list only records that local evidence covers the premises.

The [choice of wording](naming.md) affects which proofs Lath can use.
`by transitivity` requires composition through a shared endpoint, even if
a separate assumption states the answer directly. `by automatic reasoning`
allows any supported method within the budget. To specify the exact
application, write `by Lean lt_of_le_of_lt lower upper`.

## Equality and order in a chain

> If x = y and y ≤ z, then x ≤ z.

```text
theorem substituteBound
  let x, y, z ∈ ℝ
  assume e : x = y
  assume h : y ≤ z
  show x ≤ z
proof
  calculation
    x = y  by e
      ≤ z  by h
end
```

An equality preserves the chain's order relation. A chain consisting entirely
of equalities proves equality. Any strict link makes the result strict.
Writing `show x < z` above yields `proof.conclusion_mismatch` with actual
relation `x ≤ z`. The exact conclusion and every individual reason must match
before the proof reaches Lean.

## Search scope

Search uses local assumptions, earlier locally complete declarations and
a typed rule set over reals and naturals. The following table covers basic
equality and order. [Completion](completion.md) also handles algebra, order
chains, natural embeddings, normalization and recursive premises.

| Lath method | Evidence required | Result | Example Lean term |
| --- | --- | --- | --- |
| `by transitivity` | x ≤ y, y < z | x < z | `lt_of_le_of_lt h k` |
| `by transitivity` | x < y, y ≤ z | x < z | `lt_of_lt_of_le h k` |
| `by transitivity` | x < y, y < z | x < z | `lt_trans h k` |
| `by transitivity` | x ≤ y, y ≤ z | x ≤ z | `le_trans h k` |
| `by transitivity` | x = y, y = z | x = z | `Eq.trans h k` |
| `by weakening a strict inequality` | x < y | x ≤ y | `le_of_lt h` |
| `by weakening equality to an inequality` | x = y | x ≤ y | `le_of_eq h` |
| `by reflexivity` | identical endpoints | x ≤ x | `le_refl x` |
| `by reflexivity` | identical endpoints | x = x | `rfl` |
| `by adding one` | x : ℝ | x < x + 1 | `lt_add_one x` |
| `by symmetry` | x = y | y = x | `Eq.symm h` |
| `by congruence` | x = y, z = w | x + z = y + w | `congr (congrArg Add.add h) k` |

The [worked example](../examples/semantic/methods.lath) uses reflexivity
after unfolding a definition, applies congruence to addition, reverses an
equality and combines two bounds. Compare the [Lean proof](../examples/semantic/methods.lean)
with the reconstructed steps.

```sh
python3 -m lath from-lean examples/semantic/methods.lean
python3 -m lath search examples/semantic/methods.lath next_below_limit s4
python3 -m lath roundtrip examples/semantic/methods.lean
```

An earlier theorem takes the parameters in declaration order, followed
by named proofs of its assumptions and then its universal arguments. The
caller may use different names. A conclusion containing an existential
cannot supply a specific witness for another theorem. Search checks the
domain, infers a consistent substitution, then locates the required facts.
For instance, an earlier theorem proving `∀ t ∈ ℝ, a + t ≤ b + t` under
`h : a ≤ b` can supply `x + z * z ≤ y + z * z` under `p : x ≤ y`.
The elaborated arguments are `x y p (z * z)`.

Search lists complete direct applications first and reports partial templates
if it cannot construct a proof. A missing intermediate point may prevent
even a template from being inferred. Recursive applications have bounded
depth and work. Run `make lean` to replay the generated terms through Lean.
