# Dependency and axiom audits

Apply the [claim policy](language.md#evidence-and-transitions) to the exact
source revision and the actual checked declarations. The two inventories
answer different questions. An author's premise reference survives even
if the proof term reduces away that premise. The kernel can also use an
instance or helper that the author never named.

## Source premises

Call `premises::assess(source, unit, approvals)` with trusted pairs of
source SHA-256 and declared axiom name. The default list is empty. Resolve
names to unique declaration identities before collecting obligations. A
duplicate, changed source, alias or spelling at a use site cannot authorize
an assumption. The ordinary resolver continues to supply no approvals.

The [source report](../../crates/lath/src/mir/premises.rs) lists every
explicit axiom, its authorization and each declaration's transitive
assumptions. An approved axiom keeps the label `axiom`. Its closed
proposition can be used as a typed premise. Never drop a binder or local
hypothesis to obtain one. Pending users of that premise are
`conditional_pending`, including indirect users. The whole unit is at
most conditional even if the assumption has no users. Unapproved axioms
are rejected. Conjectures, holes, unavailable premises and invalid
applications remain visible. This source analysis always has
`verified: false` and `kernelAudit: null`. It sends no extra axiom to Lean.

## Checked evidence

Use `Frozen::capture_audited` before generating candidates. This mode
requires the [closure extension](../protocol.md#dependency-closure) for
both interpretations in the [independent comparison](correspondence.md)
and for both later endpoints. The checked path uses the default
foundation. It currently refuses manuscripts with explicit extra axioms,
including authorized premises. Conditional proof replay needs a separate
implementation that checks the exact authorized proposition.

1. The [adapter](../../backends/lean/Main.lean) follows checked kernel
   references from every declaration and every lifted proof. Include the
   types, definition bodies, proofs, opaque values, projection structures,
   inductive families, constructors and recursor rules. Reject unresolved
   identities, unsafe or partial declarations and disagreement with
   Lean's own axiom collector.
2. The [Rust client](../../crates/lath/src/closure.rs) reconstructs all
   local edges from the closed Core graphs. For each root walk the whole
   graph independently. Reject dangling, duplicate, unreachable or
   misordered records, imported references to locals, cyclic local proofs
   and inconsistent axioms. Mutual recursion in imported families is
   allowed. Bound the sum of visited nodes and edges across all roots at
   16,777,216 per audit. Materializing names charges their UTF-8 length
   and one JSON value per entry against a further 32 MiB budget.
   Exhaustion withholds the result.
3. Pass the unchanged source and unit and both fresh replies to
   [`Frozen::audit`](../../crates/lath/src/correspondence/audit.rs).
   Check all four inventories and every common imported constant, require
   independent structural agreement and reject stale or cancelled
   evidence. Report each root's sorted transitive dependencies and actual
   axiom use, including changes between endpoints. The foundation permits
   only `Classical.choice`, `Quot.sound` and `propext`. An extra axiom in
   a definition also blocks the claims that use it.
4. For standalone definition units use `audit::verify_definitions`. Both
   independently generated renderings are checked again after capture.
   The returned record retains the four raw exchanges and the decision.
   A theorem audit leaves `verified` false until the explicit compiler
   can also replay the author's steps, obligations and method choices.
   A failed audit reports the cause with `audited` and `verified` false.

Each exchange uses a fresh command state. Closing a worker revokes its
outstanding comparisons, including after a timeout or transport error.
Keep the checked imports, adapter, private transport and compiler in the
trusted boundary. A saved report supports inspection only.

## Public checks

Run `make backend` and then `python3 tools/qualify.py run K03` after
provisioning. The [suite](../../tests/qualification_audit.py) checks
source authorization, kernel graphs, actual axiom differences, holes,
conversion errors, missing records and session faults. It submits
[100 distinct inputs](../../crates/lath/src/isolation.rs) in two orders
in separate workers. Each failed lookup first runs before the referenced
declaration in the reference worker. The other worker interleaves those
lookups with successful and partially failed declarations. Compare
diagnostics, proof terms, expansions and audits exactly after excluding
exchange timing and request identity.
