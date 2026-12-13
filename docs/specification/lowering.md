# Rust manuscript resolution

The [Rust resolver](../../crates/lath/src/mir/mod.rs) consumes one complete
[parser tree](parser.md). It resolves the local content of a source unit.
For the public preview run the following commands with provisioned inputs.

```sh
cargo build --release --locked --offline
target/release/lath-preview resolve < examples/step_bound.lath
python3 tools/qualify.py run R02
```

The `resolve` probe uses the standalone unit `Main`. A local diagnostic
gives exit 2. The harness probe `resolve-batch` takes an array of objects
with `source` and `unit` and returns the corresponding reports. Individual
failures stay in their reports. Neither interface executes a proof or reads
additional files. These are development probes. See the [toolchain
contract](toolchain.md) for the distribution CLI.

## Reading a report

- `verified` is always false. `complete` says only that lowering produced
  no diagnostics. An application, automatic request or method can have a
  well-typed goal and still lack a proof.
- `mir` is the [v2 graph](mir.md) with original tokens, half-open byte
  ranges, origin identities and signature selections. Recovered trees
  and syntax nesting beyond 128 levels have no mathematical graph.
  The parser still retains their source. The resolver never reparses a
  printed expression, computes a proof from prose or substitutes a guessed
  domain when typing is ambiguous.
- `diagnostics` gives the code, original span and, when a graph exists,
  the syntax identity. Type diagnostics can include the operand, expected
  type and candidate domains. Locally detected proof errors or exhaustion
  keep the affected obligations open.
- `declarations` lists the ID, name, state and sorted transitive source
  dependencies. A pending claim needs further checks. A conjecture cannot
  supply proof evidence. This probe has no approval channel for additional
  axioms. An incomplete or rejected dependency blocks its callers.
- `libraryUses` records the ID, name and reason of each recognized
  external head from the [legacy vocabulary](../../lath/vocabulary.py).
  Nested applications have their own head positions. An argument name
  must resolve in scope, apart from the named binary operations admitted
  by the [explicit proof grammar](explicit.md). The MIR retains
  the absence of a lexical binding for an external constant. Pinning the
  actual Lean expression and checking its application remain mandatory.
- `obligations` keeps the owning step, reason ID and name, typed goal,
  arguments, ordered context and available premises by ID. An implicit
  inference has a null reason ID. A named hole retains its written label.
  A typed term is an array starting with its operation and type. A reference
  continues with the binder or declaration ID. A quantifier continues
  with its binder ID, domain and body. A number retains its spelling.
  Other operations retain ordered operands. Witness substitution acts on
  identities. Induction removes the original variable from both branches,
  substitutes zero and the successor, and binds the predecessor hypothesis
  only in the successor case.

Local comparisons cover direct evidence, logical actions, membership,
composition and the [scope fixtures](scope.md). Check only the four
arithmetic methods specified by those fixtures at this stage. Other
methods keep the required typed obligations for search and replay even
on negative examples. A local application can supply the exact argument
domain from its declared binders or a quantified premise. The resolver
checks the domain before elaboration. An explicit natural embedding is
required to supply a natural argument to a real parameter. Never use a
successful lowering as acceptance of a method.
Limits on reduction and obligation construction are explicit
failures. R04, N02 and N03 must check the actual derivations.

## Public controls

The [v1 comparison](../../tests/lowering_reference.py) fixes the intersection
with the earlier grammar before executing the tests. The
[additional controls](../../tests/qualification_lowering.py) compare every
field of the Rust graph with the separate specification interpreter,
including typed identities, contexts and candidate signatures. Replacing
one reason at a time by a named hole exposes the expected judgment at
that point. Compare this against the original and masked Rust obligations.

A regression in a three-claim chain originally misclassified the third
claim as rejected after the first acquired a hole. Retain the unavailable
dependency and propagate incompleteness to both users. Check the same
chain with an unauthorized axiom and a conjecture. None of these controls
substitutes for the [independent Lean targets](../milestones/independent-fixtures.md).
