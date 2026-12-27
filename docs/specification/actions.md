# Proving a step and exchanging checked manuscripts

Use the [v2 service](service.md) for these read-only operations. A CLI file,
an editor and an agent use the same snapshot, selectors, proof search and
verification policy. The following examples use the provisioned Rust
preview.

```sh
target/release/lath-preview prove examples/strict_bound.lath strict_bound s1 --json
target/release/lath-preview import examples/larger.lean
target/release/lath-preview import examples/larger.lean --explicit --json
target/release/lath-preview export examples/larger.lath --json
target/release/lath-preview roundtrip examples/larger.lath --json
```

## Prove one step

Use `prove FILE DECLARATION STEP` with the same selector as `inspect`
and the same budget as `search`. For example, send the following request
to `serve --protocol 2`.

```json
{"version":2,"id":1,"method":"prove","params":{"unit":"Main.lath","source":"lemma keep\nlet P : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby ?reason\nend\n","declaration":"keep","step":"?reason"}}
```

The first complete candidate in this example is the named premise `h`.
Its explicit spelling is `Lean h`. The proposed manuscript retains both
assumptions in order and changes only `?reason` after `by`. The replacement
keeps tabs, comments and individual line endings outside the reason.
Inspect `search` for the original goal and context. The selected
`candidate` always has `verified: false`. It records the suggestion,
including any argument substitutions and the chosen premise identities.

### Choose a premise

Send `search` with the same parameters. In protocol v2 each row of
`result.candidates` has a `candidateId` and a `complete` flag. For the
example above, the local `h` and `k` both have type `P`. Their distinct
premise IDs and UTF-8 name spans appear in
`premiseSources[0].premise`. For `h` the role is `head`, since the
assumption alone proves the goal. In an application, `argument` records
a zero-based prerequisite position and `link` a nested derivation index.
`remaining` names the open conditions and `missing` gives their typed forms.
A complete suggestion still has `verified: false`.

To try `k`, copy its `candidateId` into the `prove` parameters. For a
standalone file containing this example, the following commands select
by the premise name in the current menu and replay by identity.

```sh
target/release/lath-preview search Main.lath keep '?reason' --json > choices.json
choice=$(python3 -c 'import json
rows = json.load(open("choices.json"))["result"]["candidates"]
[row] = [c for c in rows if c["kind"] == "local" and c["name"] == "k"]
print(row["candidateId"])')
target/release/lath-preview prove Main.lath keep '?reason' --candidate "$choice" --json
```

The proposal reads `by k`. A new search recomputes the choice from the
current snapshot, unit, budget, goal, step, reason and complete candidate
record. Use the same build and settings. The service accepts no proof text
or numeric rank in `candidateId`. An unknown or stale ID gives
`proof.unknown_candidate`. A choice still missing evidence gives
`proof.incomplete_candidate`. Both leave the source untouched and return
exit 2 without trying another proof. Supply `--revision` or `--snapshot`
for a separate stale-input check before search.

### Replay the selected step

With no explicit choice, the service checks the first candidate with no missing prerequisites.
For a local quantified premise it writes the actual operand in binder
order. For a [derivation](derivations.md) it replays the written reason
or the bounded automatic inference proposed for the hole. A written
reason can already be the selected proof, yielding an unchanged proposal.
Require the same root, inference steps and proof term. For an indexed
application check the resolved head and premise identities in order.
Never try a later candidate to hide a failed replay.

The service freezes the original mathematical statements, then checks the
proposed source as a whole. Inspect `before`, `after`, `after.comparison`
and the audit records. Replacing one hole leaves any other holes explicit.
Only the proposed manuscript in `source` can earn a verified result.
`revision` identifies the original bytes. `after.revision` identifies the
proposal. `diff.span` is a half-open UTF-8 byte range in the input,
and `replacement` is the exact replacement for that range. A proof
suggestion requires review. `applied` stays false. Use a separate
[revision-checked repair](repairs.md) for an author-approved edit.

An explicit choice can also have a separate `stepAudit` if unrelated
holes remain. The service checks the edited declaration and context
against the original and replays the isolated step with its actual
binders and operands. The surrounding manuscript keeps
`state: "incomplete"`, `verified: false` and exit 1. No draft can
supply verification credit to the document. The
[editor quick fix](lsp.md#choose-a-reason) uses the same trial.

The admitted direct applications include the indexed constructors
`Iff.intro`, `Or.inl` and `Or.inr`, order antisymmetry `le_antisymm`,
and `Set.Subset.refl` and `Set.Subset.trans`. Reflexivity supplies the
actual set argument. Conjunction uses `conjunction` with the two selected
premises. Each application still requires scope resolution, the original
premise identities and complete kernel replay.

An exhausted search reports `proof.search_limit`. No complete candidate
reports `proof.unresolved`. An indexed candidate can require an application
outside the admitted proof grammar or library. In that case
`proof.unsupported` preserves the candidate and withholds a replacement.
A different inference or operand on replay gives `proof.candidate_mismatch`.
These outcomes give no proof credit. Step replay requires a self-contained
manuscript. A linked project still needs verification of the full graph.

## Import and export

`import FILE` runs the [closed Lean importer](lean-import.md), reconstructs
a [reading](readings.md) and verifies it. The CLI-only option `--explicit`
selects direct applications with no search. `export FILE` verifies the Lath
input, checks the generated Lean through the importer, then recovers and
verifies Lath again. Plain CLI success prints the checked output. Add
`--json` for the complete [conversion record](conversion.md). The v2
methods `import` and `export` take the original UTF-8 source. The method
determines its language.

* On import, `text` is the verified `reconstructed` Lath.
* On export, `text` is exactly `import.source`, the Lean text which passed
  reimport. When a presentation is necessary, `presentation.code` holds
  that spelling and `lean` retains the compiler's original emission.
* Follow `original`, `lowLevel`, `reading` and `replay` for both endpoints,
  typed Core, proof terms, instances and dependency inventories. The service
  compares the full evidence including auxiliary declarations and axiom use.
* `fidelity` distinguishes archived source bytes and comments from checked
  proof structure and recovered mathematical wording. Only `natural` or
  `structured` with complete evidence can return checked text. Opaque
  retention or unsupported input preserves the original and diagnostics,
  returns null `text` and fails conversion. The compatibility commands
  `from-lean` and `to-lean` remain unverified previews.

## Project round trip

Use `roundtrip DIR --json` at a locked project root. Selecting a Lath file
in that project also checks the whole [project conversion](project-conversion.md).
Use the project budget without a command-line override. The input receipt
and the linked graph have distinct digests. The service checks the manifest,
settings, lock, environment, input resources and all revisions against
a held capture. `linkedSnapshot` must match `bundle.snapshot`. The directory
result uses the input snapshot as its `revision`. A file result uses the
selected input revision and returns that file's recovered `text`.

Inspect `inventory`, `bundle`, `conversion`, `files`, `modules` and
`restored` for the ordered project declarations, checked export, recovered
files and fresh verification of the restored project. The bundle can
contain private material. No operation writes a project, source or lock.

The [command contract](toolchain.md#results-and-migration) defines exit
codes. Missing or inconsistent evidence prevents success even when an
individual kernel check accepted a declaration.
