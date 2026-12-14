# Mathematical lint

Run `lint` on one Lath manuscript or a locked project directory. The Rust
preview accepts the following commands from the checkout.

```sh
target/release/lath-preview lint tests/lint/Clean.lath
target/release/lath-preview lint tests/lint/Warnings.lath --json
target/release/lath-preview lint tests/lint/Errors.lath
```

The first manuscript is clean. The second gives advice, including two
different spellings for the same relation on natural numbers. The third
fails with six mandatory errors. To inspect its first open goal, find
`proof.hole` in the JSON diagnostics and read its typed `evidence.goal`,
`context` and `premises`. The dependent lemma has its own
`proof.incomplete_dependency` finding.

## Scope and status

`lath-preview lint PATH [--root ROOT] [--budget N] [--json]` uses the
[project resolver](project.md) and the [proof service](completion.md).
The same revision, settings, package lock, dependencies and environment
determine the input snapshot. The default search budget is 512 per step.
A budget from 0 through 4096 overrides the configured value for this
request and enters its identity. A zero budget disables search.

- A standalone manuscript needs no manifest or lock. An explicit root
  requires a project. Missing or stale project metadata prevents review.
- A locked file request validates its project and selects that manuscript
  and its imported modules. A project directory selects the manuscripts
  together. [Linked checks](typesetting.md) give each projected claim
  and dependency a fresh local name. Check the declaration identity,
  revision, name range and each resolved use against the original module.
  Display the author's spellings in diagnostics. Map ranges, related
  locations and suggestions back to the original bytes. Withhold a
  suggestion if its spelling is ambiguous. An empty selection
  fails. The command never initializes a project or refreshes a lock.
- Protocol v2 accepts method `lint` with `params.source` and optional
  `unit`, `revision`, `snapshot` and `budget`. With a process-bound root,
  supply a relative unit and the exact bytes of its file. A stale revision
  or snapshot fails with `edit.conflict`. A source-only request uses
  standalone settings.
- Lint never modifies a manuscript, writes a patch or applies a suggestion.
  A successful review alone cannot certify a theorem.

| Exit | Meaning |
| --- | --- |
| 0 | Review completed without errors. Warnings may remain. |
| 1 | A mandatory finding or an advisory promoted to error blocks success. |
| 2 | Invocation, configuration, input, project graph, revision or lock error. |
| 3 | The required service, environment or checking evidence is unavailable. |

A changed proof must pass the independent comparison, kernel replay and
dependency audit again. Removing a binder or hypothesis changes the
mathematics even when its name is unused. Treat that change as a separate
decision with a new baseline.

## Two views of one review

Both views go to stdout. The default view has one tab-separated line per
finding, ordered by file, start byte, end byte and code. The seven fields
are severity, diagnostic ID, fix class, start, end, file and message.
A dash denotes an unavailable location. Byte ranges are half-open offsets
in the original UTF-8 bytes, including every CR and LF. Backslashes, tabs,
newlines and other control characters in fields are escaped. The final
line has four fields, `summary`, exit code, finding count and snapshot
digest or a dash.

`--json` emits one [v2 envelope](service.schema.json). Its `snapshot` and
`revisions` identify the reviewed input. A missing identity has an
`identityReason`. Each diagnostic includes `file`, `span`, `code`,
`category`, `severity`, `message`, `related`, `suggestions` and `fixClass`.
Use the reported filename with each byte range. Graph errors can name
the file while leaving the range null. Findings with proof evidence
also link the declaration, step or supporting terms where available.

The result carries `verified: false` even when the original proof checks
successfully. Use `result.exitCode` for the review outcome and
`result.check` for the underlying checks. `result.revision` identifies the
selected file or the whole snapshot for a directory. `result.lint`
version 1 reports the effective advisory levels and additional checks.
A single standalone check retains its completion and kernel reports.
For a multi-file review, inspect the file reports in `check.files` or
the linked proof records in `check.claims`.
Unavailable results use the envelope's error field. Missing evidence,
a failed comparison or an open obligation always prevents success.

A suggestion carries `revision`, `span`, replacement `text` and `class`.
The displayed `fixClass` is the highest class among the suggestions,
ordered `none`, `safe`, `review`, `semantic`. An empty list has class
`none`. The current previews require author review. A suggestion with
`verified: false` never carries a verdict for an edited file. Supporting
checks describe the precise reconstruction examined by the service.

## Rules and evidence

The [diagnostic catalog](toolchain.md#diagnostic-rules) defines the
mandatory examples and all configurable advice. Every checker, linker
and verifier error remains mandatory, including errors outside that
table. A diagnostic for an unfinished dependency gives the path to the
missing evidence. A cited premise of the wrong type shows the expected
goal and the actual premise type when the reference resolves.
Generated Lean diagnostics stay available in the underlying check.
An error in a proof must not turn incidental Lean warnings about the
generated program into reports about the author's use of premises.

For a linked proof, `evidence.dependencyPath` lists the package-qualified
declarations from the affected claim to the reported dependency. A
reference to an intermediate lemma can explain more than one failure.
For example, suppose `Study.C.finalClaim` cites `B.middle` and that lemma
cites `A.early`, whose proof has a hole. The original `proof.hole` marks
the hole in `A.lath`. Two `proof.incomplete_dependency` findings mark the
bytes of `B.middle` in `C.lath`. One path ends at `Study.B.middle`.
The other continues to `Study.A.early`. Each finding identifies its
endpoint in `evidence.dependency`. Its `related` locations point to the
declaration names along that path, in order after the affected claim.
Use the file named by each location to interpret its byte range.

The same distinction applies when a proof depends on an unapproved
axiom. The `axiom.unapproved` path reaches the axiom itself. A separate
`proof.rejected_dependency` identifies a rejected intermediate lemma.
Neither the hole nor the axiom gives a dependent claim proof credit.
When the cited proof is checked but has the wrong type,
`proof.reason_type_mismatch` marks the written reference in the caller.
The related location identifies the cited declaration name in its own
file. The expected and actual typed propositions remain distinct.

Only exact advisory IDs are legal in `[lint.levels]`. The accepted levels
are `warning` (the default), `off` and `error`. For example, a project can
require canonical operators while retaining other advice.

```toml
[lint.levels]
"lint.notation" = "error"
```

Refresh the lock explicitly after changing the manifest. Unknown IDs,
wildcards and overrides for mandatory codes are configuration errors.
A comment cannot change policy. CLI and session requests reject attempts
to supply exclusions, verdicts or proof evidence.

| Advisory | Basis of the finding |
| --- | --- |
| `lint.shorthand` | A grammatical abbreviation such as `calc` or `auto` has an expanded form. A raw library application such as `by rfl` can be marked explicit if recompilation preserves the checked output. Comments and unrelated names do not count. |
| `lint.notation` | An operator such as `<=` has a canonical spelling such as `≤`. |
| `lint.mixed_notation` | Spellings differ within one declaration for the same resolved operation signature. Related ranges identify the other uses. |
| `lint.unused_variable` | Complete use information shows no reference to the binder. Check implicit uses before reporting it. |
| `lint.unused_assumption` | The checked proof omits a named assumption. The original premise remains in the statement. |
| `lint.duplicate_assumption` | The later assumption has the same typed proposition in scope. A related location points to the first. |
| `lint.redundant_step` | A link inside a longer calculation repeats the same resolved endpoint under equality or weak order. |
| `lint.automation` | A broad automatic step combines multiple inferences. The trace gives the premises and the reconstructed term. |
| `lint.vacuity` | A checked proof derives falsity from the stated premises alone. The service can use a checked step in that exact context or check a separate proof of falsity. A contradiction under a temporary assumption is insufficient. |
| `lint.procedural` | Consecutive explicit applications have a checked declarative reconstruction. |
| `lint.library_names` | Multiple explicit library names have exact mathematical reconstructions. |

For vacuity and reconstruction findings, follow `evidence.check` into
`result.lint.extraChecks`. The additional source and evidence describe
the check performed for that finding. They do not replace the original
proof. With incomplete proof evidence, withhold use, vacuity and
replay-based judgments. A missing warning gives no guarantee that the
premises are consistent or the argument minimal.

The [public controls](../../tests/qualification_lint.py) pair each rule
with a trigger and a clean control, compare both output formats and
check the input tree before and after read-only operations.
