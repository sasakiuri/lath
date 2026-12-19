# Lath v1 public reference

This is the public contract for the Linux x86-64 GNU development
distribution. The [installation tutorial](../installation.md) starts
from a provisioned checkout. The [decision rules](v1.0.0.md) govern
release and platform claims. The version of an installed binary comes
from `lath --version`. The language, project files, wire protocols and
intermediate representations have separate version numbers.

## From a manuscript to evidence

Save the [example theorem](../../examples/strict_bound.lath) and
[Lean original](../../examples/strict_bound.lean) together outside a
project. Run these commands in that directory.

```sh
lath doctor --json
lath inspect strict_bound.lath strict_bound s1 --json
lath check strict_bound.lath --json
lath verify strict_bound.lath --against strict_bound.lean --expand strict_bound --json
lath ci strict_bound.lath --json
```

The first step uses `hab` to get `a ≤ b`. The second uses `hbc` to reach
`a < c`. Reversing either premise changes the input theorem. A local
check cannot approve that change. The comparison must preserve the
ordered claims and pass kernel checks and dependency audits. Inspect
`result.statementPreserved`, `result.verified` and the expansion for
`strict_bound`. CI reports its eight stage outcomes separately. Treat
exit 1 as a negative observation, 2 as invalid input and 3 as unavailable
evidence. An open goal or a failed search gives no refutation.

### Which specification to use

The following contracts govern the installed Rust implementation. In
source-tree examples replace the executable path ending in `lath-preview`
with the installed `lath`. The [Python grammar](../spec.md), [Python
MIR](../mir.md) and archived CLI document the migration oracle. Use the
[service migration table](../specification/service.md#migration-from-the-python-preview)
for exact field changes and [installation migration](../installation.md#move-from-the-previews)
for compiler and lock identity. Preserve the original source and review
dependency changes before explicitly refreshing a lock.

| Subject | Normative references and boundaries |
| --- | --- |
| Language v1 | [Syntax](../specification/grammar.toml), [typing and proof judgments](../specification/language.md), [catalog](../specification/catalog.md), [method names and aliases](../naming.md) and [scope](../specification/scope.md). Names, ordered binders, domains, definitions, premises, goals and their scopes are part of the claim. |
| Source and mathematical IR | [Lossless parsing](../specification/parser.md), [graph v2](../specification/mir.md) and [lowering](../specification/lowering.md). Offsets are half-open UTF-8 byte ranges. Keep origins, implicit choices and spelling. Recovery trees are incomplete. |
| Evidence | [Independent correspondence](../specification/correspondence.md), [explicit proofs](../specification/explicit.md), [derivations](../specification/derivations.md), [completion](../specification/completion.md), [theorem index](../specification/theorem-index.md) and [axiom policy](../specification/audit.md). Preserve actual evidence and every remaining obligation. |
| Exchange | [Admitted Lean](../specification/lean-import.md), [checked conversion](../specification/conversion.md), [readings](../specification/readings.md) and [project exchange](../specification/project-conversion.md). Preserve explicit applications if their mathematical reconstruction is ambiguous. |
| CLI and API | [Command effects](../specification/toolchain.md), [proof service v2](../specification/service.md), [JSON Schema 2020-12](../specification/service.schema.json), [diagnostics and lint](../specification/lint.md), [tests](../specification/testing.md) and [CI](../specification/ci.md). The wire contract includes lexical checks in addition to the schema. |
| Projects | [Setup](../specification/setup.md), [manifest and lock v1](../specification/project.md) and [modules](../specification/modules.md). Use explicit local dependencies and a pinned offline environment. A stale lock is a failure. |
| Editing | [LSP](../specification/lsp.md), [formatter](../specification/formatting.md), [trials](../specification/repairs.md), [writes](../specification/repair-storage.md), [proof and exchange operations](../specification/actions.md) and [incremental checks](../specification/incremental.md). Require the original revision and project snapshot for a project repair. |
| Papers | [Paper links](../specification/paper.md) and [LaTeX](../specification/typesetting.md). Read the claim labels, including open, conditional and unavailable results. Generated text and citations carry no proof authority. |

### Client boundaries

The 23 commands in the [P0 matrix](../specification/toolchain.md#one-command-surface)
share the same proof service. The public entry point is `lath`.
Use `--json` for one-shot v2 replies, `lath serve --protocol 2` for
ordered JSON Lines or `lath lsp` for LSP 3.17. A v2 request has exactly
`version`, integer `id`, `method` and `params`. For example, send this one
line followed by LF to an unbound service.

```json
{"version":2,"id":1,"method":"verify","params":{"unit":"Main.lath","source":"lemma keep\nlet x : ℕ\nshow x = x\nproof\nby reflexivity\nend\n"}}
```

Match the reply ID, snapshot and revisions before displaying a result.
Read diagnostics and the method-specific evidence. Never accept a verdict
from a client. Reject duplicate keys, unknown fields and missing evidence.
The stream frame limit is 32 MiB including LF. LSP uses UTF-16 positions
and Content-Length framing. The [private Lean adapter](../protocol.md#lean-adapter)
uses its own session and request IDs. The Rust implementation modules and
qualification probes are development interfaces outside the client ABI.

### Trust and limitations

* Audit the full transitive closure, including private dependencies. Record
  actual uses of `propext`, `Classical.choice` and `Quot.sound`. The CLI
  grants no extra assumptions. A trusted approval for an exact declaration
  and source can support a conditional result only. Holes, conjectures,
  revoked evidence, unexpected axioms and unavailable workers withhold
  unconditional verification.
* Use the closed first-order fragment over the declared types, sets and
  total functions. General dependent types, free prose interpretation and
  arbitrary Lean programs are outside it. Lean input requires exactly the
  approved `Mathlib.Data.Real.Basic` import and supported declarations.
  Report natural, structured, opaque and unsupported outcomes separately.
  Retaining opaque bytes cannot establish a checked conversion.
* Search is bounded. The default is 512 units per step with depth 8.
  A candidate requires a new complete check. A statement change needs a
  new baseline. Formatting produces a read-only proposal. Use an explicit
  reviewed write for proof repairs.
* The incremental library can reuse complete standalone proof evidence.
  Its linked graph path returns `incremental.link_only` without proof
  credit. Use full project verification for linked claims. A successful
  `build` checks linkage. A green project test or CI result does not
  qualify a release.
* Support requires the pinned Linux image and native filesystem checks.
  Keep the installation immutable. External paper and bibliography tools
  require separate provisioning. The closed catalog and the
  [conditional scope decisions](scope.md) limit advertised features.
* The [public samples](../mathlib-sample.md) and
  [historical measurements](../baseline/8e7b9c5.md) are calibration
  material. See [evaluation](../evaluation.md) for every denominator,
  including 100 paired manuscripts, 50 library declarations and the
  paired generation and repair arms. Publish outcomes only for the
  reviewed candidate under the frozen evaluation plan.

Verify the [frozen reference inventory](public-contracts.sha256) from
the repository root with `sha256sum --check docs/release/public-contracts.sha256`.
A contract change requires a fresh review of the affected suites.
See the [test map](coverage.md) for the check responsible for each
mandatory obligation. Follow the [ledger](../milestones/tasks.toml)
for actual evidence and outstanding work.
