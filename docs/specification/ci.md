# Read-only project checks

Run `lath ci Main.lath --json` or `lath ci path/to/project --json` after
[provisioning](setup.md). A standalone manuscript uses the default policy.
For a project, selecting a file identifies the caller's revision and still
checks the whole locked graph. A directory selects its snapshot as the
revision. Add `--snapshot SHA256` to reject a changed input. The v2
[service](service.md) accepts the same operation with a source and logical
unit. Only the host process can bind a root. The editor and agent cannot
submit a path to open, a test result or an earlier stage receipt.

## One snapshot

Capture the original bytes, effective settings, dependency contents and
pinned environment before work. Verify identity again at every independent
project acquisition, after the last observation and before publishing the
result. The Lean session and import attestation must still be live. No
operation refreshes a lock, edits a file, runs a project-provided command
or publishes generated output.

The result contains a revision, state, exit code, diagnostics and eight
ordered stages. Each stage records its own name, snapshot, state, exit code,
diagnostics and evidence. These are the required observations for a pass.

| Stage | Evidence |
| --- | --- |
| dependencies | Input, settings and environment digests, physical revisions and the complete linked module inventory. Identical locked copies in a diamond share one linked representative. |
| formatting | Reparsed canonical byte digests match every representative. A spelling ambiguity or difference prevents a pass. |
| lint | Complete review under the captured rule levels, with no mandatory or promoted error. Advice remains visible. |
| compilation | All declarations have a complete local plan, source revision and generated code digest. |
| verification | Both kernel replays correspond to the independently read original statement, with matching generated code and typed declaration evidence. |
| tests | A nonempty run of all declared cases or all derived declarations, with unique IDs, matched observations and input and evidence digests. |
| axioms | All declaration dependency inventories are present, audited and permitted. No conditional claim is accepted as unconditional. |
| obligations | Each declaration has a count of checked steps and no open obligation. A definition may have zero proof steps. |

The four declaration stages consume one assessment. A linked claim uses
its original ID, the source projection with its exact origins, and the
kernel record for its dependency closure. The full assessment is available
from `audit` on the same snapshot. `check` reports the local compilation
result. A complete local plan can still be rejected by Lean. Only `verify`
can report unconditional document verification among these checks. A
successful CI result always has `verified: false`. A passing project run
does not establish release qualification.

## Failure and recovery

The stage states are `passed`, `failed`, `invalid`, `unavailable` and
`blocked`. Independent stages continue after a negative observation.
The exit is the maximum severity, with 0 for complete success, 1 for
negative results, 2 for input or configuration errors and 3 for unavailable
evidence. Blocked stages retain a nonzero exit and null evidence. An
invalid invocation fails before the pipeline starts.

Failure to acquire or retain the shared inputs invalidates the entire
pipeline. The dependency stage carries the cause and the remaining stages
are blocked. A failed acquisition may have a null snapshot. An interrupted
CLI run latches SIGINT or SIGTERM and cancels the current worker. A revoked
session cannot certify work on a retry. Present the current file and
snapshot to a fresh request after resolving the cause.

For example, a manuscript containing `by ?gap` reports `proof.hole` and
fails the obligations stage. A formatting difference alone yields exit 1
without rewriting the manuscript. A stale precondition reports
`edit.conflict` with exit 2. Cancellation reports `ci.cancelled` with
exit 3. The [qualification tests](../../tests/qualification_ci.py) compare
the original files and metadata after each read-only operation, compare
CLI and stream results and corrupt real successful evidence at each stage
inside the test build.
