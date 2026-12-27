# Proof service v2 and migration

The Linux x86-64 Rust preview exposes read-only proof, review, exchange
and publishing previews through one service. Local [project setup](setup.md),
[repair](repairs.md) and [article output](typesetting.md) have separate
command-line permissions. The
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
lath-preview check examples/strict_bound.lath --json
lath-preview audit examples/strict_bound.lath --json
lath-preview ci examples/strict_bound.lath --json
lath-preview doc examples/strict_bound.lath --json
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

For the methods below except `capabilities`, pass a manuscript as the
first CLI argument or `params.source` in a session. The defaults are
standalone `Main.lath` (`Main.lean` for Lean) and 512 units per proof
step. For the same snapshot as a file request,
supply its exact bytes and the same relative `unit` in v2. A name alone
does not load a file. An operator can bind a session at launch with
`--root DIR`. Bound sessions require v2 and a safe relative unit whose
captured bytes equal the submitted source. Never send a root in JSON.
Only the CLI accepts a project directory in place of a file. In a bound
session, a request for a project operation still requires the original
text and its relative unit. This selects the locked project already
bound by the operator. A stream cannot enumerate an arbitrary directory.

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

Source requests accept an optional integer `budget` from 0 through
4096, except for a linked project round trip, which requires the locked
budget. An explicit override changes the snapshot even if it repeats the
default. Optional v2 `revision` and `snapshot` preconditions must match
exactly. A revision is lowercase SHA-256 of the entire unmodified UTF-8
source. Preserve CRLF, indentation and comments. A step needs both
`declaration` and a unique `step` such as `s1`, `?first` or `line:8`.
Numbers and lines start at one. A `since` premise and conclusion share
a step number and budget. All source spans are half-open byte ranges.

| Method and extra CLI arguments | Additional JSON parameters | Result and negative control |
| --- | --- | --- |
| `capabilities` | Empty object | Supported methods and live Lean handshake. Parameters are rejected. |
| `check` | Common v2 source fields | Local compilation and obligations. A missing reason prevents a pass. |
| `audit` | Common v2 source fields | Complete declaration, axiom and dependency checks. Unapproved axioms fail. |
| `ci` | Common v2 source fields | Eight required stages on one snapshot. A missing stage prevents a pass. |
| `doc` | Common v2 source fields | LaTeX and displayed proof states. Unresolved references prevent generation. |
| `format [--check]` | Optional v2 boolean `check` | [Checked layout](formatting.md) for one Lath manuscript. Decline the proposal if the checks cannot establish preservation. |
| `ir` | Optional `lean` | Local resolution with [MIR v2](mir.md) or restricted Lean declarations. Malformed syntax fails before proof checking. |
| `test` | Common v2 source fields | Run the [mathematical test inventory](testing.md) with complete case observations and no verification credit. |
| `lint` | Common v2 source fields | [Writing and proof diagnostics](lint.md) on the same locked snapshot. A review cannot confer proof status. |
| `inspect DECL STEP` | Step fields | The selected goal, context and pending obligations. A missing or ambiguous selector is an input error. |
| `search DECL STEP` | Step fields | Ordered candidates, substitutions, evidence, remaining premises and work. A zero budget produces no accepted proof. |
| `prove DECL STEP [--candidate ID]` | Step fields in v2, optional `candidateId` | Replay the selected candidate on the entire manuscript. Omit the ID to try the first complete candidate. |
| `simplify DECL STEP` | Step fields in v2 | [Replay a prefix of identity laws](simplification.md) with the selected budget and show the remaining equality. |
| `explain DECL STEP` | Step fields | Inspection plus local derivation, conditions and residual goal. A term alone cannot certify the step. |
| `verify` | Optional `lean`, `against`, `baselineLean`, `expand` and `search` | Complete proof checks. A failed reason, hole or changed claim prevents verification. |
| `compare --against FILE` | Required `against`, optional `baselineLean` | Verify a Lath candidate against an independently interpreted original. Changed bodies and goals fail even if Lean accepts the candidate. |
| `try DECL STEP REPLACEMENT` | Step fields, `revision`, `replacement`, optional v2 `draft` | One proposed line and two checked reports. Reject stale input and multiline or commented replacements. Never write. |
| `import` | Common v2 source fields | Checked Lean to Lath conversion. An unsupported declaration withholds the output. |
| `export` | Common v2 source fields | Checked Lath to Lean conversion. A failed reverse import withholds the output. |
| `roundtrip` | Optional `lean` | Checked conversion archive. Opaque, retained and unsupported forms cannot receive conversion credit. |

The v2 additions `check`, `audit`, `ci`, `doc`, `prove`, `simplify`, `import` and
`export` use `source` and optional `unit`, `budget`, `revision` and
`snapshot`. `prove` and `simplify` add `declaration` and `step`. These methods
reject language overrides. `import` requires Lean and rejects a
`.lath` unit. The others require Lath and reject a `.lean` unit.
For `ci` and `test` a supplied source unit must end in `.lath`.
The seven v1 methods, parameter restrictions and reply framing remain
unchanged. A v1 client must select v2 before requesting an added method.

Only the one-shot CLI or the local Rust file API can publish an edit.
The JSON Lines methods remain read-only, including in a session bound
to a project. Requesting `apply` there returns `method_not_found`.
Use `apply FILE DECL STEP REPLACEMENT --revision HEX` with the exact
approved line. Include `--snapshot HEX` in a project. The command runs
a fresh trial and keeps the original claims fixed throughout.
See the [repair contract](repairs.md) and
[filesystem requirements](repair-storage.md).

### Commands outside the stream

The one-shot commands `init DIR [--name NAME]`, `build DIR [--lock]`
and `doctor [DIR]` support `--json`. Each successful response has a
null ID and `verified: false`. Initialization creates the manifest and
lock without replacement. A build refreshes the lock only on an explicit
`--lock`. Both return the original linked receipt plus `revision` and
`diagnostics`. Without `--json` they retain their previous package
framing. The [setup contract](setup.md) describes the receipt hashes.

`doctor` always returns v2. Without a directory it checks the installation
and worker, uses the environment digest as its revision and returns null
project identity with a reason. With a directory it checks the project's
lock and uses the input snapshot. For these three setup operations on a
project with no manuscripts, the envelope revision map contains the two
metadata hashes. The embedded manuscript map stays empty. Every response
with a non-null snapshot requires a nonempty envelope revision map.

### Compilation, verification and audit

`check`, `audit`, `ci`, `test`, `lint`, `doc`, `verify` and `roundtrip`
accept a project root on the CLI. For `check`, `audit`, `ci`, plain
`verify` and `roundtrip`, selecting a Lath file in a project also
selects the locked project. The result revision identifies the selected
file, or the input snapshot for a directory. Comparisons, expansions and
Lean searches remain single-manuscript operations. A directory cannot
select a baseline, expansion or search query. Standalone `verify` and
Lean verification keep their existing reply shapes.

For `check`, `audit` and project `verify`, read `result.assessment` for
the input receipt, effective budget, units and raw evidence. Check
`unitsSha256` against the ordered `units` array serialized as compact
UTF-8 JSON with sorted object keys and no trailing newline. Standalone
assessments carry one `document`. Project assessments carry `claims`
keyed by the package, module and declaration name. Each checked claim
retains its source projection, dependency identities, two kernel replies
and independent comparison. Resolve temporary names through the ordered
projection origins. Public diagnostics use the original paths and bytes.

`result.summary` has four stages. Each records `passed`, `exitCode`,
`diagnostics`, `count` and ordered `declarations`. Match the identities
and count to the original declarations, including private ones.

| Stage | Required observation |
| --- | --- |
| `compilation` | Complete typed resolution, emission and a candidate for each obligation. `codeSha256` hashes the emitted program bytes. |
| `verification` | Independent interpretation, accepted endpoints and matching typed evidence. `coreSha256` hashes the corresponding declaration in the first kernel result, using the same JSON encoding as `unitsSha256`. |
| `axioms` | Audited transitive dependencies and axiom use for each declaration, with no additional authorization. |
| `obligations` | Every obligation checked, with no residual goal, hole or blocked proof. |

`check` reports the compilation stage's outcome. A local pass can still
have a failed verification in the assessment. Both `audit` and project
`verify` require all four stages. Of these three operations, only a
successful `verify` sets the outer `verified` field to true.

### Read-only CI

`ci` fixes the inputs before checking. It never refreshes the lock,
formats a file in place, changes a proof or publishes artifacts.
Read `result.stages` in this exact order.

1. `dependencies` checks the input and dependency identities.
2. `formatting` checks the original bytes against the formatting proposal.
3. `lint` applies mandatory findings and the configured advisory levels.
4. `compilation` checks the local proof plans.
5. `verification` checks the original mathematics.
6. `tests` requires the complete [test inventory](testing.md).
7. `axioms` checks the transitive audit.
8. `obligations` checks for remaining goals and blocked proofs.

Every stage carries `name`, `snapshot`, `state`, `exitCode`, `diagnostics`
and `evidence`. A pass needs a nonempty evidence object. Require all
eight names in order and every stage snapshot equal to the envelope
snapshot. Compare these values explicitly, since the schema checks their
shape. Missing, skipped, stale or cancelled work cannot pass. A stage
that cannot run is `blocked` with a nonzero code. Stage diagnostics
remain available even when the envelope combines repeated findings.

The dependency and lint evidence identifies the selected revisions.
Compare the canonical formatting hashes to the manuscript bytes.
The four proof stages carry ordered declaration records. The test
stage lists the case IDs, files, classes, statuses and input and
evidence digests. Use `audit` or `test` with the same snapshot for the
underlying records. A stage summary cannot be resubmitted as proof.

The highest stage code determines the result and envelope exit code.
The corresponding states are `passed`, `failed`, `invalid` and
`unavailable` for 0 through 3. After dispatch, a CI input failure can
return all eight rows and exit 2 with `error: null`. If input capture
failed, the snapshot, revisions, stage snapshots and result revision
are null and the envelope explains why. A malformed invocation can
instead return a null result and an error. A passing CI report carries
`verified: false`. It grants no independent release qualification.

### Proving one step

[`prove`](actions.md) searches the same goal as `search`. By default it selects
the first complete candidate. To choose another, pass the exact
`candidateId` from that search. Use the same unit, bytes, step,
settings and environment. Each candidate lists the source spans of
the facts it uses in `premiseSources`. The service rejects an unknown
or stale choice with `proof.unknown_candidate` and a partial choice with
`proof.incomplete_candidate`. These return exit 2 without a proposal.
An explicitly supplied stale revision or snapshot gives `edit.conflict`
before search. Clients using version 1 retain their existing search format.

A complete candidate still requires an admitted spelling and kernel replay of the entire proposed manuscript against the frozen
original claims. Inspect `search`, `candidate` and `replacement`. The
replacement covers the reason alone, excluding `by`. The proposal and
the search candidates remain read-only. An attempted replay preserves
the proposed `source`, `diff`, `before`, `after`, `axiomDelta` and
`dependencyDelta`. Only the full successful replay can set
`result.verified` to true. `applied` is always false.

An exhausted search (`proof.search_limit`), no complete candidate
(`proof.unresolved`) or no admitted spelling (`proof.unsupported`)
returns exit 1 with a null replacement. The last case retains the
candidate. None of these outcomes refutes the goal.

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

`import` and `export` print checked text by default. With `--json`,
`result.text` holds the exact `reconstructed` manuscript for an import
or `import.source` for an export. Both keep the complete archive,
including the imported evidence, `lowLevel` declaration layouts and
inventories, and the audited replay. Require checked proof structure
in `fidelity`. Bytes and comments are archived. The `naturalWording`
flag is true only for class `natural`. A rejected or incomplete
conversion returns null text, diagnostic evidence and exit 1.
The CLI option `import --explicit` requests direct rendering with zero
search budget and the same verification requirements.

A [project round trip](project-conversion.md) uses `scope: "project"`.
The `bundle` contains the module layout, lock digest and checked Lean
program. Its snapshot must match `linkedSnapshot`, the identity that
includes the linked module artifacts. Keep the separate input snapshot
from the envelope. Require both `conversion` and `restored` to be
checked conversions. Inspect `inventory`, `modules` and `files` for
the ordered dependencies and recovered sources. A selected file also
returns its restored bytes in `text`. A directory returns null text.
A rejected project conversion returns null bundle and text. No stream
accepts a caller-supplied bundle or an output directory.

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

### Article generation

`doc` renders the standalone manuscript or the root package in
dependency order. The default CLI output is LaTeX. Use `--json` to
inspect the [article record](typesetting.md), including `tex`,
`texSha256`, `items`, `formulas`, `citations`, `references` and
`claims`. The outer state and verdict describe the displayed
declarations. Inspect individual claims for the evidence of imported
dependencies. A generated draft can exit 0 while a displayed claim is
still incomplete, a conjecture or rejected. Unresolved references fail
with exit 2. Unavailable evidence prevents publication and exits 3.

Only the one-shot `doc --output DIR` can publish `article.tex` in a new
directory. The `output` receipt gives the file name and digest after
publication. For stream requests and previews `output` is null.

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
| Checked conversion and project verification | Use `import` or `export` for audited text. For project `roundtrip` read the two checked archives and the recovered files. Plain project `verify` returns an assessment and summary. Existing file-only proof queries retain their response shapes. |
| `try --revision`, `--draft`, `apply` | A revision is optional for a CLI trial and required for a stream trial or a write. A project write also requires the original snapshot. Only an explicitly selected draft permits an isolated step audit to authorize a write. |
| `format` | Print a read-only proposal for a Lath manuscript. Use `--check` for byte equality and `--json` to inspect the evidence. The service method requires v2. |

The pre-existing Rust probes, including `tokens`, `term`, `batch`,
`definition`, `request`, `syntax`, `resolve`, `search-batch`, `settings`,
`modules` and `project`, retain their separate schemas. Never infer proof
credit from a parser, graph or build result.
