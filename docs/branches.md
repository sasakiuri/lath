# Cases and induction

## Splitting a weak inequality

> Suppose a ≤ b and b < c for real numbers a, b, c. If a < b, then
> a < b < c. If a = b, substitution gives a < c. These two cases exhaust
> the possibilities.

[The Lath proof](../examples/split_bound.lath) makes both paths explicit.

```text
theorem split_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  cases hab
  case strict inequality hlt
    calculation
      a < b  by hlt
        < c  by hbc
  case equality heq
    calculation
      a = b  by heq
        < c  by hbc
end
```

In [Lean](../examples/split_bound.lean), `rcases lt_or_eq_of_le hab with hlt | heq`
creates two goals. Both branches inherit `hab` and `hbc`. Only the first gets
`hlt : a < b`, and only the second gets `heq : a = b`. Each calculation starts
with an explicit left side and must establish the original goal `a < c`.

Steps are numbered across the whole declaration. The equality case starts
at `s3`. Using `by hlt` there fails because `hlt` is out of scope. Using
`by hab` also fails because `a ≤ b` cannot establish `a = b`. Inspect the two
contexts and verify the complete proof from the repository root.

```sh
python3 -m lath inspect examples/split_bound.lath split_bound s1
python3 -m lath inspect examples/split_bound.lath split_bound s3
python3 -m lath verify examples/split_bound.lath
python3 -m lath roundtrip examples/split_bound.lean
```

## Induction on a natural number

> For every natural number n, we have n ≤ n + 1. At zero this follows
> because every natural number is nonnegative. If k ≤ k + 1, taking
> successors gives k + 1 ≤ (k + 1) + 1.

[The Lath proof](../examples/step_bound.lath) names the predecessor and
induction hypothesis together.

```text
theorem step_bound
  show ∀ n : ℕ, n ≤ n + 1
proof
  take n
  induction n
  case zero
    calculation
      0 ≤ 0 + 1  by nonnegativity of natural numbers
  case successor k ih
    calculation
      k + 1 ≤ k + 1 + 1  by monotonicity of the successor
end
```

The [Lean proof](../examples/step_bound.lean) uses `intro n` and
`induction n with`. For the predicate `P(n) = (n ≤ n + 1)`, step `s1`
establishes `P(0)`. Lean infers the argument of `Nat.zero_le _` from the
right side `0 + 1`. Step `s2` must establish `P(k + 1)` using the local
`k : ℕ` and `ih : k ≤ k + 1`. Addition associates to the left.

Writing `by ih` at `s2` proves only `P(k)`. Inspecting the goal reveals that
both endpoints need a successor. The method `by monotonicity of the successor`
applies the successor to both sides of the weak inequality in `ih`.
The resulting proof term is `Nat.succ_le_succ ih`. The zero case has no
induction hypothesis.

```sh
python3 -m lath inspect examples/step_bound.lath step_bound s2
python3 -m lath from-lean examples/step_bound.lean --explicit
python3 -m lath verify examples/step_bound.lath
python3 -m lath roundtrip examples/step_bound.lean
```

## Verification boundary

The supported form has one split per proof. Each branch contains its own
`calculation`, and a single `end` closes the theorem. Both branches must close.
A hole in either one leaves the theorem unfinished.

The [preferred spellings](naming.md) describe the alternatives in the
manuscript. The inspection field `branch` keeps the identifiers `lt`, `eq`,
`zero` and `succ` for existing clients. Use `from-lean --explicit` to see
the exact library applications, such as `by Lean Nat.succ_le_succ ih`.

With Lean 4.19.0 and the pinned Mathlib, `#print axioms` reports
`propext`, `Classical.choice`, and `Quot.sound` for `split_bound`.
The proof of `step_bound` uses no axioms. To reproduce the Lean checks
independently, run the following after the [build](../README.md).

```sh
for name in split_bound step_bound; do
  { cat "examples/$name.lean"; echo "#print axioms $name"; } |
    lake env lean -DautoImplicit=false --stdin
done
```
