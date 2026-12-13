# S03 scope counterexamples

At `3f35f24cce8fa2138d3606eb809c90b934cc034e` the initial seven
test groups passed. Manual inspection identified the following omissions.
That run cannot establish S03. Replay each using `tools.spec_scope.check`.

A newly introduced witness or arbitrary name must be fresh even if
the intervening proof step occurred after the goal was written.
The following manuscript returned pending without a diagnostic.
Expect `scope.capture`. Also test the existential with `choose n = 0`.

```text
lemma t
show ∀ n : ℕ, n = n
proof
have n : (0 : ℕ) = 0 by reflexivity
take n
by reflexivity
end
```

Membership in an intersection is valid evidence for inclusion.
This manuscript reported `proof.inclusion` after premature reduction.
Expect pending without a diagnostic. The local outcome carries no proof
credit.

```text
lemma t
let A, B : Set ℕ
let x : ℕ
assume s : (A ∩ B) ⊆ A
assume h : x ∈ A ∩ B
show x ∈ A
proof
by inclusion s h
end
```
