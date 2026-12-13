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
  calc
    x < z  by ?join
end
```

Save the text as `join.lath` and run
`python3 -m lath search join.lath joinBounds '?join'`.
The goal fixes the two endpoints of `lt_of_le_of_lt`. Matching the premises
against `lower` and `upper` fixes the common intermediate term to `y`.
The resulting entry in `candidates` is

```json
{
  "reference": "lt_of_le_of_lt lower upper",
  "type": "x < z",
  "origin": "Mathlib.Order.Defs.PartialOrder",
  "remaining": [],
  "bindings": {"a": "x", "c": "z", "b": "y"},
  "evidence": ["lower", "upper"],
  "verified": false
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
python3 -m lath try join.lath joinBounds s1 'x < z  by lt_of_le_of_lt lower upper'
```

Only a successful verification of the unchanged statement with no unresolved
obligations or unapproved axioms makes the proposed repair valid. An empty
`remaining` list only records that local evidence covers the premises.

## Equality and order in a chain

> If x = y and y ≤ z, then x ≤ z.

```text
theorem substituteBound
  let x, y, z ∈ ℝ
  assume e : x = y
  assume h : y ≤ z
  show x ≤ z
proof
  calc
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

Search uses local assumptions, earlier locally complete theorems without
quantifiers, and the following table of Lean lemmas specialized to the reals.

| Reason | Evidence required | Result |
| --- | --- | --- |
| `lt_of_le_of_lt h k` | x ≤ y, y < z | x < z |
| `lt_of_lt_of_le h k` | x < y, y ≤ z | x < z |
| `lt_trans h k` | x < y, y < z | x < z |
| `le_trans h k` | x ≤ y, y ≤ z | x ≤ z |
| `le_of_lt h` | x < y | x ≤ y |
| `le_refl x` | x : ℝ | x ≤ x |
| `lt_add_one x` | x : ℝ | x < x + 1 |
| `rfl` | identical terms | x = x |
| `Eq.symm h` | x = y | y = x |
| `Eq.trans h k` | x = y, y = z | x = z |

An earlier theorem takes real variable names in declaration order, followed
by named proofs of its assumptions. The caller may use different names.
Search infers all arguments it can from the goal and available assumptions.
It requires a consistent binding for each parameter. Search lists complete
applications first and shows partial templates only if there are no complete
applications. It performs one step and does not recursively prove premises.

Run `python3 -m unittest tests.test_reasons tests.lean_reasons` to check
the local matching rules and replay all ten built-in reasons through Lean.
