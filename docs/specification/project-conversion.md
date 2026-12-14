# Checking a paper across package boundaries

The Linux x86-64 Rust preview can export and reimport a complete locked
[project](project.md). Its input includes every linked module in the root
and local dependency packages. Only the original project can supply file
identities, imports and access rights. A Lean proof alone cannot tell a
reader which of two packages defined a name or whether a lemma was private.

## A paper with two meanings of `value`

In the [example manuscript](../../crates/lath/examples/project_conversion),
`Study` depends directly on `Number` and `Scale`. Each dependency exports
a natural number called `value`. A short reference would be ambiguous.
The definition in `Study.Draft` uses both qualified names.

```text
define both : ℕ = Number.Base.value + Scale.Base.value
```

The source uses these four files in dependency order. The names of the
package directories have no mathematical role.

| Project path | Module | Declarations in file order |
| --- | --- | --- |
| `vendor/Number/Seed.lath` | `Number.Base` | `hidden`, `step`, `value`, `next`, `inner`, `fixed`, `twin` |
| `vendor/Scale/Base.lath` | `Scale.Base` | `value`, `increasing` |
| `Notes/Tools.lath` | `Study.Draft` | `both`, `selected` |
| `Conclusion.lath` | `Study.Conclusion` | `conclusion`, `reverse` |

The export list in the first file selects `value`, `next`, `fixed` and
`twin` in declaration order. The public definition `step` remains internal
to that module. The definition `hidden` and lemma `inner` are private.
The proof of `conclusion` uses `Draft.selected`, which uses `fixed`, which
uses `inner`. Replacing `fixed` by `twin` proves exactly the same claim.
It changes the proof dependency and fails comparison.

## Operations

Use a [worker](../rust-worker.md) started with `Worker::start_provisioned`
and the absolute project root. A development session opened with
`Worker::start` cannot certify the project. Both that session and a
cancelled session must return `project_conversion.unavailable`.
The [service](../../crates/lath/src/project_conversion.rs) exposes
three read-only functions in `lath_preview::project_conversion`.

| Call | Result |
| --- | --- |
| `roundtrip(root, worker)` | Export the original paper, check the generated Lean, recover the linked files and check them again. |
| `compare(root, worker, bundle)` | Check a proposed Lean program against the frozen project, recover it and check the reconstructed project. |
| `compare_many(root, worker, bundles)` | Hold one project snapshot while checking 1 to 64 proposals. Check every proposal independently. |

Each operation requires the lock for the executable actually running the
check. Capture the manifest, project bytes, bibliography, local dependency
inputs and approved environment before conversion. Check the worker's
executable and session, then recheck the held inputs and environment on
return. A stale lock or a changed input invalidates the operation.
Individual proposal errors are separate in a batch. A revoked worker or
a cumulative serialized result above 96 MiB blocks the whole batch.

## File identities and checked terms

1. Use the [module graph](modules.md) to determine package, namespace,
   relative source path, revision, direct imports and declaration order.
   Check the [paper links](paper.md) in each package. A qualified
   declaration ID consists of the package, module and local name.
   Its ordered slot also determines a temporary Lean identifier such as
   `LathProject0`. If that prefix occurs anywhere in the sources, try
   `LathProject1X` through `LathProject127X`. Refuse potential capture
   if no prefix is available. Reject a declaration or binder that would
   capture a protected library name before assigning temporary names.
   The identifier is local to one snapshot.
2. Combine the declarations in a single private checking manuscript.
   Replace only declaration names and references whose exact source
   ranges and targets agree in the linker and mathematical IR. Link it
   again and check all direct and transitive project dependencies. A
   temporary name never grants access to the corresponding declaration.
3. Apply the [checked reading procedure](readings.md). Check the
   [independent targets](correspondence.md) and require the same typed
   evidence through export, [safe import](lean-import.md) and replay.
   If an alternate spelling of generated code is needed, check it
   against the real export before using it. Reconstruct project dependencies
   from checked constants and the [full audit](audit.md). Check direct
   and transitive project edges against the linked declarations.
4. Restore the original headers, local declaration names, visibility,
   declaration forms and surrounding paper text. Take the mathematical
   statements and bodies from the recovered manuscript. Resolve every
   recovered reference to its original identity. Relink the files within
   the original package boundaries and check the paper links again.
   Compare the restored project to the imported Lean program with fresh
   kernel checks. Require the same proof terms, instance choices, auxiliary
   declarations, complete closure and axioms.

The version 1 `bundle` has format `lath.project`, the original `snapshot`
and `lockSha256`, ordered `modules` and the safely importable `lean` text.
Each linked module gains a `paper` array of the exact UTF-8 fragments before,
between and after its declarations. Each declaration gains its `alias`.
A comparison permits changes to `lean` only. Added evidence, mismatched
metadata, a missing field or a reordered declaration cannot bypass the
fresh check. The bundle can include private material. Treat it with the
same access controls as the original project.

A successful report has `status = converted`, `verified = true` and
`converted = true`. Inspect `projection`, `bundle`, the reconstructed
`files` and their new `modules`. The `inventory` pairs each qualified ID
with its temporary alias, direct project dependencies, project closure,
instance slots and actual axiom set. The `conversion` and `restored`
records retain the full evidence. A supplied bundle also has a
`comparison` against the initial projection. Reconstructed declarations
can change formatting and proof wording. The source and lock stay untouched.

Explicit project axioms and conjectures prevent conversion. Holes, invalid
proofs, unknown or private imports, unsafe Lean commands and incomplete
evidence also fail. A presentation may exceed the standalone fragment.
The standalone text limit is 4 MiB and the approved Lean input limit
is 1 MiB with at most 256 declarations. The checked operation returns
an error for unsupported or retained input. It gives no partial credit.

## Reproducing the public controls

After provisioning the pinned environment, use the same qualification
executable for explicit lock creation and all checking operations.

```sh
cargo build --release --locked --offline --example project_conversion_probe
python3 -m unittest -v tests.qualification_project_conversion
```

The [suite](../../tests/qualification_project_conversion.py) creates three
fresh roots in separate processes, varying the file creation order. Each
run checks the complete inventory against handwritten file and dependency
tables and [an independent Lean manuscript](../../crates/lath/examples/project_conversion/Expected.lean).
The test reconstructs the reachable graph from each checked declaration
and compares typed terms by ordered operands, de Bruijn indices, binder
kinds, universes and instance roles. It checks the full axiom set for
the real inequality and the empty sets for the other twelve declarations.
Stable evidence includes the original snapshot, complete bundle, restored
files, graph, inventory and structural comparison. Process IDs, request
numbers and elapsed times are specific to a run.

The two reflexivity proofs make a difference that a claim-only check
would miss. In the explicit manuscript, `by Lean rfl` proves
`value = value` by applying reflexivity to `value`. A second manuscript
uses `by reflexivity` in both places. The derivation unfolds `value` to
`0 + 1`. Its own round trip must preserve that proof, including the
addition and numeral instances. The test constructs both expected Core
applications independently. Exactly the proofs of `inner` and `twin`
gain direct dependencies on `HAdd.hAdd`, `OfNat.ofNat`, `instAddNat`,
`instHAdd` and `instOfNatNat`. Comparing this second project with the
original unexpanded Lean manuscript must fail at the proof of `inner`.

Other controls change an assumption, a definition, the selected local
premise, a proof dependency, order, identity or access. They also try
forged evidence, stale metadata, an altered dependency, a missing lock,
a cancelled session and unsupported or invalid Lean. A definition called
`add_comm`, private lemma called `rfl` and binder called `le_refl` must
each fail with `module.capture`. The public examples
exercise this fragment only. They cannot establish release qualification.
