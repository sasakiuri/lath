# Proof service v2 and migration

The Linux x86-64 Rust preview exposes read-only proof operations and an
explicit local [repair command](repairs.md). The
[JSON Schema](service.schema.json) defines requests and replies. Use
`$defs/request`, `$defs/response` and `$defs/legacyResponse` for their
individual shapes. Apply the lexical, source and evidence checks below
as well. Schema validation alone never grants proof status.

For an editor that speaks the Language Server Protocol, start
`lath-preview lsp` on standard input and output. The
[language server](lsp.md) uses JSON-RPC with Content-Length framing,
open buffers and UTF-16 positions. Its `textDocument/formatting` request
uses the shared formatter and returns either no edits for unchanged text
or one whole-document edit for the current buffer. Discard stale results
and let the editor decide whether to apply an edit.

## Calling the service

Build the provisioned preview with `cargo build --offline --locked --release
--bin lath-preview`. Run `target/release/lath-preview` in the following
examples. Use the same binary and distribution across clients.

```sh
lath-preview inspect examples/strict_bound.lath strict_bound s1 --json
lath-preview search examples/larger.lath larger line:7 --budget 512 --json
lath-preview explain examples/strict_bound.lath strict_bound s1 --json
lath-preview ir examples/strict_bound.lath --json
lath-preview format examples/strict_bound.lath --check --json
lath-preview test examples/strict_bound.lath --json
lath-preview verify examples/strict_bound.lath --expand strict_bound --json
lath-preview compare examples/strict_bound.lath --against examples/strict_bound.lean --json
lath-preview serve --timeout 90 --protocol 2
```

The last command accepts JSON Lines on stdin. The `agent` and `editor`
entry points run the same session. Each request gets exactly one ordered
reply followed by LF, including after a malformed request. A clean EOF
exits 0. A fatal stream error exits 3. The frame limit is 32 MiB including
LF in either direction. Discard an oversize request through the next LF.
For an oversized reply emit one `response.limit` error with exit 3,
the original integer ID and the complete captured snapshot and revision
map when available. If even that error exceeds the limit, return null
identity and explain why. Never publish truncated evidence or a subset
of the revisions. This framing limit applies to JSON Lines. The one-shot
CLI can print a larger complete report. The independent Lean adapter
frame limit applies to both. Retain no declarations, manuscript or
verdict for the next request.

```json
{"version":2,"id":1,"method":"search","params":{"unit":"Main.lath","source":"lemma keep\nlet x : ℕ\nshow x = x\nproof\nby ?reason\nend\n","declaration":"keep","step":"?reason"}}
{"version":2,"id":2,"method":"verify","params":{"unit":"Main.lath","source":"lemma keep\nlet x : ℕ\nshow x = x\nproof\nby reflexivity\nend\n"}}
{"version":2,"id":3,"method":"inspect","params":{"source":"lemma keep","declaration":"keep"}}
```

The first request returns suggestions with `verified: false`. The second
requires two checked endpoints, an independent comparison and an audit.
The last fails with `invalid_params` because it lacks a selector. No syntax
recovery or claim inferred from a partial tree can certify a manuscript.

The four request fields are required. Supply an integer version and a
signed 64-bit integer ID. IDs may repeat across sequential editor calls.
Booleans, floats and exponent notation cannot stand in for integer tokens.
Reject duplicate keys after escape decoding, unknown fields, null values
and parameters from a different method. Pass source, replacement and
baseline as UTF-8 text. No client message can supply a host path, settings
table, verified flag, kernel request, saved evidence or axiom authorization.

Use `serve --protocol 1` or `--protocol 2` to require one editor version.
Without that flag each request selects its version, with v2 errors for
undecodable frames. Editor versions are independent of the private
[Lean adapter v2](../protocol.md#lean-adapter). Its request IDs increase
within one worker. The handshake checks the provisioned imports, features
and trust level. A fault, cancellation or timeout discards worker state.
The next checked operation starts a fresh worker. Set `--timeout` to a
finite positive number of seconds, at most 3600, per exchange.

On the first checked operation, authenticate the executable and imports
against the pinned environment, including standalone inputs. Launch
exactly that executable. Recheck the environment and child process
before each use and before releasing its reply. If the worker dies, is
cancelled or loses that binding, discard all evidence and report exit 3.
Never replace a worker in the middle of a request. Local inspection,
search and IR queries do not start a worker.

### Sources and methods

Except for `capabilities`, pass a file as the first CLI argument or
`params.source` in a session. The defaults are standalone `Main.lath` and
512 units per proof step. For the same snapshot as a file request,
supply its exact bytes and the same relative `unit` in v2. A name alone
does not load a file. An operator can bind a session at launch with
`--root DIR`. Bound sessions require v2 and a safe relative unit whose
captured bytes equal the submitted source. Never send a root in JSON.

For `ir`, `verify`, `compare` and `roundtrip`, the CLI infers Lean from
the exact suffix `.lean`. In v2, omitting `lean` applies the same rule
to `unit`. An explicit boolean takes precedence. Without either field
the default is Lath, as in v1. The selected language also determines
which verified endpoint serves expansion and semantic search requests.

Use [shared project discovery and lock checks](project.md) before proof
analysis. Reopen file-backed inputs before publishing results. The proof
snapshot hashes the canonical receipt containing its version, mode,
manifest and lock hashes, effective settings and digest, environment
digest, revision map and auxiliary inputs. This receipt exists even for
invalid source. The build receipt additionally includes linked artifacts.
A project snapshot binds dependencies. It cannot supply a proof of an
imported theorem. Standalone proof operations require a self-contained
declaration scope.

All source requests accept an optional integer `budget` from 0 through
4096. An explicit override changes the snapshot even if it repeats the
default. Optional v2 `revision` and `snapshot` preconditions must match
exactly. A revision is lowercase SHA-256 of the entire unmodified UTF-8
source. Preserve CRLF, indentation and comments. A step needs both
`declaration` and a unique `step` such as `s1`, `?first` or `line:8`.
Numbers and lines start at one. A `since` premise and conclusion share
a step number and budget. All source spans are half-open byte ranges.

| Method and extra CLI arguments | Additional JSON parameters | Result and negative control |
| --- | --- | --- |
| `capabilities` | Empty object | Supported methods and live Lean handshake. Parameters are rejected. |
| `format [--check]` | Optional v2 boolean `check` | [Checked layout](formatting.md) for one Lath manuscript. Decline the proposal if the checks cannot establish preservation. |
| `ir` | Optional `lean` | Local resolution with [MIR v2](mir.md) or restricted Lean declarations. Malformed syntax fails before proof checking. |
| `test` | Common v2 source fields | Run the [mathematical test inventory](testing.md) with complete case observations and no verification credit. |
| `lint` | Common v2 source fields | [Writing and proof diagnostics](lint.md) on the same locked snapshot. A review cannot confer proof status. |
| `inspect DECL STEP` | Step fields | The selected goal, context and pending obligations. A missing or ambiguous selector is an input error. |
| `search DECL STEP` | Step fields | Ordered candidates, substitutions, evidence, remaining premises and work. A zero budget produces no accepted proof. |
| `explain DECL STEP` | Step fields | Inspection plus local derivation, conditions and residual goal. A term alone cannot certify the step. |
| `verify` | Optional `lean`, `against`, `baselineLean`, `expand` and `search` | Complete proof checks. A failed reason, hole or changed claim prevents verification. |
| `compare --against FILE` | Required `against`, optional `baselineLean` | Verify a Lath candidate against an independently interpreted original. Changed bodies and goals fail even if Lean accepts the candidate. |
| `try DECL STEP REPLACEMENT` | Step fields, `revision`, `replacement`, optional v2 `draft` | One proposed line and two checked reports. Reject stale input and multiline or commented replacements. Never write. |
| `roundtrip` | Optional `lean` | Checked conversion archive. Opaque, retained and unsupported forms cannot receive conversion credit. |

Only the one-shot CLI or the local Rust file API can publish an edit.
The JSON Lines methods remain read-only, including in a session bound
to a project. Requesting `apply` there returns `method_not_found`.
Use `apply FILE DECL STEP REPLACEMENT --revision HEX` with the exact
approved line. Include `--snapshot HEX` in a project. The command runs
a fresh trial and keeps the original claims fixed throughout.
See the [repair contract](repairs.md) and
[filesystem requirements](repair-storage.md).

### Formatting

Use `format FILE` for a read-only preview. On success it prints the exact
proposed bytes, including the original line endings and final newline
choice. Use `--json` for the v2 envelope. The optional `--check` flag
also selects the envelope and reports a difference with exit 1. Neither
mode writes the file. A locked project is relinked in memory with the
proposed text. Both versions use the same settings and dependencies.

In v2 use the common source fields with `method: "format"`. Omit `check`
or set it to false for a preview. The optional `revision` and `snapshot`
preconditions identify the original input. Reject Lean files, `lean`,
`write` and unsupported formatting options. The v1 method list is
unchanged.

The result contains `text`, `revision`, `formattedRevision`, `changed`,
`state`, `exitCode`, `diagnostics`, `evidence` and `verified: false`.
Hash the proposed bytes to check `formattedRevision`. Compare both byte
strings to check `changed`. The normal state is `formatted` with exit 0,
including a changed preview. Only `check: true` with a changed proposal
produces `difference`, exit 1 and one `format.difference` diagnostic
covering the original file. The proposal and evidence remain available.
An error such as ambiguous wording, invalid syntax or unavailable evidence
withholds the proposal.

The [formatting checks](formatting.md#conditions-for-returning-a-proposal)
cover structure, obligations, comments, prose, line endings and
idempotence. Read `evidence.proofs` for the whole standalone proof or
individual claim projections. Each verified row includes the revisions
of its two proof inputs and the typed, Core and audit comparison results.
`before` and `after` are SHA-256 digests of the respective first kernel
results serialized as compact UTF-8 JSON with sorted keys, omitting
the top-level `timingsNs` and any trailing newline. Unverified rows
preserve their state and have null comparison fields and digests.
A document with no declarations can have an empty proof list. Formatting
cannot close an obligation or certify the document.

### Conversions and proof queries

Use the [mathematical reading](readings.md) for `roundtrip` and for Lean
verification. The archive records the original, proposed wording and
replayed proof. A successful conversion requires `status: "converted"`,
`converted: true`, `verified: true` and class `natural` or `structured`.
An alternative proof of the same proposition fails exact conversion.
Inspect `reading` for the chosen applications, premises and any
fallback to explicit wording. With a Lath input, `lean` contains the
checked emission. A distinct presentation for reverse import must also
pass the comparison. The final Lath text is in `reconstructed`.

The CLI preview `from-lean --explicit` replays the direct rendering once.
It retains local premises and logical forms and displays library
applications with `by Lean`. This mode sets the effective budget to zero
in the snapshot. Merely setting `--budget 0` on a normal import can
still produce a mathematical proposal and a recorded failed attempt.

For verification, `--expand NAME` requests one expansion and repeated
`--lean-search NAME` options correspond to the `search` array. These
additional queries run only on a checked compiler-generated program.
Their declarations and transitive inventories must agree with the verified
endpoint. A Meta match remains a suggestion. `--against` reads another
manuscript. In a session use baseline text and `baselineLean: true` for a
restricted Lean original. A Lean candidate requiring comparison must be
submitted as the baseline with a Lath candidate.

### Replies and evidence

Use `--json` for a single v2 object on stdout, including on failure.
The [test report](testing.md#reports-and-failure-handling) preserves
per-case evidence in both displays. A passing inventory exits 0 with
`verified: false`. Unmet expectations exit 1, invalid cases exit 2 and
unavailable evidence exits 3. The highest applicable code wins.
The default `lint` view presents the same ordered findings as text. Only
the CLI can select a directory. A stream must identify the source file.
For lint, `fixClass` summarizes the suggestions. Generated Lean warnings
remain in `result.check`. Only evidence about the original manuscript
supports a claim that its author left a binder or premise unused.
The CLI uses a null ID. `command`, `exitCode`, `snapshot`, `revisions`,
`identityReason`, `diagnostics`, `result` and `error` accompany the version
and ID. Unavailable identity has null snapshot and revisions and a reason.
Exactly one of result and error is non-null. A negative verification can
return extensive evidence in a result.

| Exit | Meaning |
| --- | --- |
| 0 | Requested query succeeded. Inspection, suggestions and local IR remain unverified. |
| 1 | Verification incomplete or rejected, changed baseline, unsuccessful trial or conversion, unmet test expectation or a formatting difference in check mode. |
| 2 | Invocation, syntax, selection, revision, schema or configuration error. |
| 3 | Unavailable worker or evidence, invalid backend response, cancellation, timeout or infrastructure failure. |

Diagnostics include a code, category, severity, message, file, span,
related locations and suggestions. Unavailable file or span is null.
Order by file, start, end and code. A repair suggestion carries its
revision, byte interval, replacement text, review class and false verdict.
A suggested reason never changes the proof state. A trial diagnostic
has the revision and spans of the proposed source. The enclosing
snapshot and revision map continue to identify the original input.

Inspect `result.verified` and the complete command-specific evidence.
For Lath verification use the [completion contract](completion.md).
Retain `resolution`, `derivations`, `completion`, `emission`, `baseline`,
`first`, `second` and `audit`. The full Core term graphs, instances,
auxiliaries and closure remain under each kernel result. Null inventories
mean unavailable evidence. An empty audited list means none were used.
A comparison freezes the original claims before checking the candidate.
It adds the original revision, independent typed claims,
differences and any measurable dependency and axiom deltas. Unavailable
inventories make the corresponding delta null.

A trial reports `before`, `after`, proposed `source`, `diff`, `impacted`,
`obligationDelta`, `dependencyDelta`, `axiomDelta`, `stepAudit` and
`applied: false`. The review diff identifies a single half-open byte range
in the original and the exact old and new text. An `apply` result adds
`newRevision` and `newSnapshot`. Both are null unless publication
succeeds and `applied` is true. The envelope always identifies the
input. A separate successful draft audit may exit 0 while the
document remains incomplete. Check `stepAudit.verified` for that narrower
result. A changed outstanding obligation invalidates the isolated audit.
For a comparison or trial, checked evidence inside the candidate
establishes only that candidate. Always read the outer verdict to learn
whether the mathematical task was preserved.

## Migration from the Python preview

Replay [the published session](../protocol.md#editor-and-agent-session),
[the repair transcript](../validation.md#single-step-repair-transcript)
and [the CLI examples](../../README.md) with the archived Python oracle.
The v1 stream retains its ID and `result` or `error` framing, including
the seven documented methods. Select v2 for exit classifications and
snapshot identities. The following changes also apply to nested result
records in the compatibility stream.

| Previous field or invocation | Rust location or migration |
| --- | --- |
| CLI JSON printed directly, input failure on stderr | Read `result` or `error` on stdout. Use `result.revision` for a new trial. Exit 0, 1 and 2 keep their categories. Infrastructure failures move to 3. |
| `source.line`, `text`, `reasonColumn`, `expected`, `actual`, `suggestion.replaceStepWith` | Display fields remain on supported local diagnostics. Use envelope `file`, `span` and `suggestions[]` for edits. Syntax locations come from the shared parser, including ranges covering an unfinished production. |
| MIR v1 `format`, `version`, binder, statement, body, proof and line fields | Read `result.mir` for v2 nodes, edges, syntax and byte origins. Follow IDs, including shadowed binders. Local declaration state replaces `localChecksPassed`. V1 hole `ref` survives in `obligations`. V2 IR obligations include all typed requirements. |
| `declaration`, `step`, `goal`, `variables`, `assumptions`, `witnesses`, `definitions` | Use the selected result. `stepId`, `typedGoal`, `premises` and ordered `context` are authoritative. `requirements` includes both judgments of a `since` step. |
| `candidates`, `reference`, `method`, `remaining`, `completion.work` | Read these display fields alongside typed `substitutions`, `missing`, `evidence`, budget, work and rank. A method can be absent. |
| `declarations[].steps[].method`, `completion.term`, `lean.status`, `lean.axioms`, `lean.unapproved`, `lean.search`, `lean.expansions` | Available in the Lath verification view. Full worker evidence and closure are under `first.result` and `second.result`. A trial's nested reports use those same endpoints. |
| `statementPreserved`, `definitionsPreserved`, `axiomDelta`, original and candidate revisions | Inspect the comparison and its typed differences. Baseline failure never disappears behind a successful candidate check. |
| Round trip `before`, `after`, `corePreserved`, `statementPreserved`, `definitionsPreserved`, `proofPreserved`, `commentsPreserved`, `textPreserved`, `axiomsPreserved` | Read `original`, `replay`, `import`, `fidelity`, `class`, `converted` and `verified`. Archived comments or bytes do not imply regenerated equality. For example, a reverse import outside the supported grammar retains the original and exits 1. |
| `--backend reference`, `--backend worker` | Worker is now the default. An unavailable legacy backend returns `migration.backend`. No fallback runs. |
| `to-lean`, `from-lean`, `from-lean --explicit` | Read-only text previews. Use `--json` for `result.text` and an always false verdict. The importer uses mathematical wording by default. Select `--explicit` for zero search budget and explicit applications. Failed import returns null text and diagnostics. |
| `try --revision`, `--draft`, `apply` | A revision is optional for a CLI trial and required for a stream trial or a write. A project write also requires the original snapshot. Only an explicitly selected draft permits an isolated step audit to authorize a write. |
| `format` | Print a read-only proposal for a Lath manuscript. Use `--check` for byte equality and `--json` to inspect the evidence. The service method requires v2. |

The pre-existing Rust probes, including `tokens`, `term`, `batch`,
`definition`, `request`, `syntax`, `resolve`, `search-batch`, `settings`,
`modules` and `project`, retain their separate schemas. Never infer proof
credit from a parser, graph or build result.
