# Checking real numerals in theorem statements

The [first K02 review](replays/ac5924ec/K02.md) covered 31 public pairs.
Full N02 qualification on `688c69cf041771288e8888d045add58ac14285f2`
[failed](N02-numerals-rejected.txt) on three independently checked claims.
The comparison refused the first proof endpoint in each case. Both
generated proofs and hand-written inputs elaborated successfully.

| Unit | First affected declaration | Original UTF-8 byte range |
| --- | --- | --- |
| Derive.Catalog14 | catalog15 | [120, 208) |
| Derive.Real0 | normal6 | [682, 806) |
| Derive.reasoning | binomial | [486, 629) |

On that revision, build the backend and `cargo build --release --locked
--offline --example derive_probe`, then run `python3 tools/qualify.py run N02`.
The second example in `grouped_catalog()` at start 14 is the smallest
failing statement.

```text
theorem catalog15
  let x, y, z, w ∈ ℝ
  show 2 * x = x + x
proof
  by doubling
end
```

The baseline used a definition of type `Prop`. In its value the
real numeral 2 referenced the closed helper `catalog15._proof_1`.
The checked auxiliary body began with the application of
`instNatAtLeastTwo`. In the type of the actual theorem the corresponding
argument was an application in place of that constant. The first
difference was at
`typeExpr.body.body.body.body.function.argument.function.argument.argument.argument.kind`.
The other two cases involve the coefficient 2 in a binomial square.

Version 2 of the [capture](../specification/correspondence.md) checks
an identity on the proposed proposition. Both independent interpretations
now put the proposition in type position. The full declaration and
auxiliary checks still apply. No rule expands or erases an instance.
The identity does not prove the manuscript. Candidate proofs still need
two actual endpoints and separate dependency and proof audits.

New public controls include real doubling, two declarations reusing
numerals 2 and 3 in hypotheses and conclusions, and a change in the
second endpoint to the true statement `1 * x = x`. The last case must
fail even though both proofs pass Lean. Malformed identity controls
change the wrapper, binder flags, repeated propositions, lambda domain,
variable scope and proof body. An old definition in the claim slot fails.
