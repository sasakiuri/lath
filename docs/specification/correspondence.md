# Independent comparison of mathematical targets

The Rust preview compares the meaning of a single source unit using the
[shared grammar](language.md) and the [pinned Lean adapter](../rust-worker.md).
It implements the structural comparison in [ADR 0002](../adr/0002-semantic-preservation.md).
The question here is whether two checked declarations express the requested
mathematics. Proof reconstruction, transitive trust and release qualification
require separate evidence.

## Capture the original

Call `correspondence::Frozen::capture` with a fresh or existing worker, the
exact UTF-8 source and its unit name before attempting a translation or
repair. No external graph, signature or cached report is accepted.

1. Resolve the original with the [MIR implementation](lowering.md). Refuse
   local diagnostics other than explicitly recorded holes.
2. Give the original bytes to the [specification interpreter](../../crates/lath/src/baseline.rs).
   It walks the shared syntax using its own binder stack, operator rules and
   mapping to Lean constants. It has no access to the resolved graph,
   generated text, proof search or candidate. Ambiguous or unresolved
   readings cannot form a baseline.
3. Independently [render the resolved graph](../../crates/lath/src/target_mir.rs).
   Follow ordered binder, operand, structure and declaration edges. Require
   the exact same declaration inventory, names, visibility, byte spans and
   kinds. Do not splice source comments, proof commands or paper text into Lean.
4. Submit both renderings to separate fresh Lean command states under the
   same checked import. Mathematical definitions have the actual declared
   types and values. Use `noncomputable def` to avoid executable compilation
   artifacts in the declaration inventory. For a theorem with proposition
   `P`, check the identity `theorem name : (P) → (P) := fun h => h`.
   The two copies of `P` have no open variables. This checks `P` in type
   position without postulating it or needing a proof of it. Never use the
   identity as evidence for the author's theorem.
5. Compare the two checked interpretations before admitting the frozen
   record. Version 2 records the input digest, unit, toolchain, manifest
   and adapter identities, declaration origins, both exchanges and holes.

Version 1 captured a proposition as the value of a definition of type
`Prop`. Lean 4.19 can lift a proof argument from that value into a separate
auxiliary theorem, for example the `Nat.AtLeastTwo` evidence for a real
numeral in `2 * x = x + x`. The author's theorem keeps this term inline
in its type. Version 2 puts the claim in type position in both independent
renderings. This avoids a difference in elaboration while retaining the
exact instance check. Recompute version 1 captures from source. The
version of the comparison follows the capture. The worker protocol and
the surrounding explicit proof report retain their own versions.

## Compare the two checked endpoints

Use `Frozen::compare` with two distinct, later `Reply` values in order from
the same worker. Each request starts from its pinned imports. The worker
retains session identity in memory only. A saved report cannot be loaded
as a checked reply. Cancellation, stale or reordered requests, incomplete
records and failed checks withhold a match.

Each endpoint must match the frozen original independently. A pair of
printers making the same mistake therefore fails even when both mistaken
proofs pass Lean. For each identity require an explicit function type
`P → P`, an explicit lambda whose domain is the same `P`, and bound
variable zero as its whole body. Compare all three propositions structurally.
Compare the domain with each actual theorem type. For a definition compare
both its type and its body.
Compare the types and owners of corresponding lifted proofs. Keep each
proof graph and its audit with the raw reply.

[Core comparison](../../crates/lath/src/core_compare.rs) checks complete
protocol-v2 evidence and compares ordered expression structure. Shared and
duplicated subterms may have different node numbers. Bound names may change,
but de Bruijn indices, binder kinds, constant identities, universes, levels,
literals, implicit arguments, explicit casts and instance terms must agree.
There is no heuristic simplification, proposition rewriting or unification.
A disagreement includes its stage, declaration, source span and first
differing field with the expected and observed fragments.

A match reports `corresponds: true` and keeps `verified: false`. Preserve
the frozen record, the two replies and the comparison together. Inspect
proof status, open holes, author choices, dependencies and axiom use
separately. A proof change can preserve a statement without preserving
the author's argument. Changes to the mathematical task require a new
baseline.

## Limits and replay

The standalone comparison covers definitions and theorem statements over
the declared arithmetic, set, function and logical fragment. It rejects
module directives, imported names, paper displays, user axioms and
conjectures here. A separate project or conditional check must establish
their environment and policies. This service neither translates arbitrary
Lean nor accepts untrusted Lean commands. The catalog, shared parser,
checked adapter and provisioned environment remain trusted components.

From a provisioned Linux development checkout run the following.

```sh
make backend
cargo test --locked --offline --lib --features qualification -- correspondence::live:: --test-threads=1 --show-output
python3 tools/qualify.py run K02
```

The feature enables test-only [fixed public controls](../../crates/lath/examples/correspondence/fixtures.rs).
Every endpoint must pass Lean first, even in the deliberately changed cases.
The suite also checks mutated MIR, missing evidence, stale replies and
cancellation. These development examples grant no independent human review.
