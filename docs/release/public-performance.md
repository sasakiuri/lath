# Public performance controls

Use the [section C workload and limits](../evaluation.md#c-performance-and-memory)
unchanged. These controls belong to the release checklist for C04. Keep the sealed cases
closed. No result from these helpers qualifies a machine or candidate.

## Reproduce the inputs

From a provisioned checkout run the following offline.

```sh
cargo build --locked --offline --release --bin lath-preview
python3 -m unittest -v tests.test_performance tests.test_public_project
python3 -m unittest -v tests.performance_project
python3 -m benchmarks.performance
```

The [generator](../../benchmarks/public_project.py) has no random seed
or external corpus. Use `inventory()` for individual SHA-256 values.
The [input tests](../../tests/test_public_project.py) pin the ordered
inventory and exercise every edit. The [live checks](../../tests/performance_project.py)
run the Rust host, build locks from the bottom up, validate the linked
graph and compare the restored graph with the original. They also run
`check` on a standalone batch and `verify` on a representative module.

* The fixed batch has 100 declarations, 20 each for logic, sets, natural
  numbers, algebra and analysis. Its five groups have no imports.
* The project has 50 logical modules with four lemmas per domain in each
  module. The two branch packages Left and Right each lock an identical
  copy of Base. The root joins them at M03. Count 51 physical manuscripts
  and exactly 1,000 linked declarations. Each import supplies evidence.
* Start each edit series from the original warm build. Edit the first
  natural-number proof in M19 for the leaf series and in M10 for the
  dependency series. M11 through M19 cite M10. The latter edit affects
  exactly ten modules including the edited module. Each series alternates
  direct reflexivity and the original cited proof for 100 consecutive
  edits. Require all original signatures to stay fixed.
* A link receipt alone carries `verified: false`. For each measured edit
  require a full kernel audit and compare all results to a separate clean
  serial check, including the changed dependencies. A link-only result or
  an unobserved invalidation makes the sample ineligible.

## Accounting

The [reducer](../../benchmarks/performance.py) checks 1,080 ordered
observations and 1,110 timing values across 14 metrics. Only the two
worker startup clocks share a process and a memory sample. They start at
launch and stop at the handshake and at the first verified result.
Use monotonic nanoseconds and retain the original observations. Warmups
are separate. The nearest rank is the ceiling of 0.95 times the sample
count, indexed from one. Check each p95 before rounding. Compare the
maximum process-tree peak against the applicable 4 or 8 GiB limit.
Any breach fails. A successful unit test of this arithmetic conveys no
information about the speed or memory usage of Lath.

The last command reads local Linux limits for the supervisor. Before
collecting any data, also pass the absolute delegation path to
`python3 -m benchmarks.performance "$DELEGATION"`. The drivers use
this second form. Record both paths up to the visible cgroup v2 root.
Check every applicable CPU quota, memory ceiling and effective CPU set.
An unlimited child cannot remove a parent's restriction. At a native
hierarchy root the non-root limit files are absent by design. When a
namespace exposes a constrained domain at the mount point, check
that domain too. Reject unknown membership, obscured mounts,
unreadable required limits or a delegation containing the supervisor.
Keep the supervisor and delegated subtree in the same visible hierarchy.
The operator must check constraints outside that view.

Exit 3 indicates an observed obstacle. Even an empty obstacle list
needs operator confirmation
of dedicated physical cores, memory, CPU mode, local SSD, isolation, cache
state and toolchain identity. Require fresh cgroup v2 peak accounting
per sample including Lean and all descendants, or a reviewed equivalent
with the same coverage. A cumulative worker peak, RSS snapshot or
per-child high-water mark cannot discharge that requirement.

## Cold CLI development run

On a dedicated qualified runner, provide the clean
[installed tree](rebuilding.md), a new output path outside the checkout
and an existing, private cgroup v2 delegation with the memory controller
enabled for children. The single-threaded supervisor needs permission
to put its own child in a new leaf. Run offline from a clean checkout.
This example assumes Linux with pidfds and the required memory counters.

```sh
python3 -m benchmarks.cold "$PREFIX" "$DELEGATION" "$OUTPUT"
```

The [cold driver](../../benchmarks/cold.py) checks the installation
inventory before and after the series. Each child enters an unused leaf
before exec. The supervisor stays outside. The clock covers process
creation through exit including JSON output. The driver waits for exit
with a pidfd. Each run uses a new process with retained OS caches.
This includes warming the installed files during inventory checks.
Never report these as cold disk reads.

Retain the host probe, environment, 30 stdout and stderr pairs, ordered
JSON Lines observations and cold summary together. The cgroup peak
includes charged anonymous memory, kernel memory and file cache of the
CLI and descendants. The final memory statistics describe the empty
leaf after exit. They cannot decompose the lifetime peak. Pages already
charged to other cgroups are outside this accounting. A resident worker,
pressure events, missing counters, timeouts, changed inputs or unmatched
proof endpoint fail the run. Require the A04 source and proof identities,
both audits, the input snapshot and the unchanged budgets. The output
covers only the cold workload. It cannot establish any other metric or
complete C04.

## Worker startup

Use the same prerequisites and a separate new output directory. The
[first command](../../tests/performance_startup.py) checks the installed
CLI and worker against each other and the reviewed A04 endpoint without
measuring resource usage. It also exercises altered proof and identity
controls. The second command requires the dedicated runner.

```sh
python3 -m tests.performance_startup "$PREFIX"
python3 -m benchmarks.cold "$PREFIX" "$DELEGATION" "$WORKER_OUTPUT" --workload worker
```

Launch 30 new installed `serve --protocol 2` processes. The first request
per process performs the Lean capability exchange. The second verifies
the same public file in memory. Both clocks start before spawn. Stop each
clock after receiving its complete response line including the delimiter.
Keep the original request and response pairs. Validate the capabilities,
proof, inventory, worker exit and whole-tree peak before counting the
observation. The first-result clock includes the handshake. Never combine
samples from separate processes or subtract internal import timings.

## Resident checks

The [resident driver](../../benchmarks/resident.py) starts a separate
installed worker for each series. Perform one full verification warmup
on the unchanged `strict_bound.lath` before the 100 timed requests in
each series. Warm verification repeats the entire check. The edit series
alternates the first calculation step between `a ≤ b  by auto` and
`a ≤ b  by hab`. Each request supplies the exact previous revision and
uses `try` to check both manuscripts without writing either to disk.
Only a verified full proof with unchanged statement, obligations, axioms
and dependencies can advance the sequence. Both forms must yield the
same reviewed A04 proof endpoint. Require fresh ordered worker request
IDs even when the text repeats.

```sh
python3 -m tests.performance_resident "$PREFIX"
python3 -m benchmarks.resident "$PREFIX" "$DELEGATION" "$WARM_OUTPUT" --workload warm
python3 -m benchmarks.resident "$PREFIX" "$DELEGATION" "$EDIT_OUTPUT" --workload edit
```

The first command is an unscored live control. The measurement commands
require a dedicated runner and separate fresh output directories. Prepare
the request outside the clock. Time from sending the request through the
last byte of the response, including transfer to the local output stream.
Validate the raw response before continuing. Keep the warmup, each request
and response, the event log, final process status and memory records.
Allow space for hundreds of full proof reports.

For a resident worker, moving only the parent between cgroups would lose
the existing Lean process and memory charges. Keep all processes inside
one fresh leaf for the entire series. For each request open a new
`memory.peak` descriptor, reset its private peak with a nonempty write
and read through that same descriptor after the response. This includes
resident charges carried into the sample. Check the lifetime maximum
independently after shutdown, including startup and warmup. No window
may exceed this maximum. The entire lifetime must stay within 4 GiB.
An unsupported reset, missing accounting or pressure event fails the run.
This use of kernel peak windows requires review as an equivalent native
measurement before any qualification credit. The driver cannot approve
its own accounting method.

### Check peak accounting before collection

Run the [accounting control](../../benchmarks/accounting.py) on the
proposed runner with a fresh output path. Retain the observation for
independent review alongside the kernel and controller configuration.

```sh
python3 -m unittest -v tests.test_controller_paths tests.test_accounting
python3 -m benchmarks.accounting "$DELEGATION" "$ACCOUNTING_OUTPUT"
```

In a new private leaf a [helper](../../benchmarks/charge.py) starts one
descendant. Only that descendant allocates the two test regions. It
touches every page of 64 MiB, unmaps it, then touches 8 MiB. At each
step read both process IDs from the leaf and inspect current charges.
Use the same per-descriptor peak windows as the resident workload.
Check anonymous memory while each allocation is held. Require a drop
on release, a smaller second peak and a lifetime maximum that still
covers the first peak after exit. Keep the replies, counters, executable
source digest, errors and the final lifetime record. A missing charge,
a reused cumulative peak or a reset that loses the lifetime maximum
invalidates the control.

The complete supervisor performs this control once in its own leaf
before dispatching any workload and checks the record's digest again
at the end. No control observation enters the workload counts. Running
this check on an approved host still requires the operator to review
the accounting method and its coverage of all descendants.

## Parsing and compilation

The [Rust batch client](../../crates/lath/examples/batch_probe.rs)
accepts exactly the reviewed 8,980 bytes. It calls the production
`parser::parse` or `derive::compile` directly, with a document root or
a 512-unit budget respectively. Both operations begin with the original
UTF-8 source. The compiler receives no cached tree. Its clock includes
resolution, proof construction and Lean emission. Neither clock includes
JSON serialization, transport, the independent checks or kernel replay.

```sh
cargo build --offline --locked --release --example batch_probe
python3 -m unittest -v tests.test_batch tests.performance_batch
python3 -m benchmarks.batch "$DELEGATION" "$PARSE_OUTPUT" --workload parse
python3 -m benchmarks.batch "$DELEGATION" "$COMPILE_OUTPUT" --workload compile
```

The first two commands are unscored. The last two need the dedicated
runner, independent output directories and the same reviewed resident
memory accounting described above. The driver records the client,
source and revision, requires one audited warmup, then takes 100 samples
in one process. Keep all 101 responses per series. Validate the Rust
monotonic interval against the enclosing transport interval. Every result
must match the independently checked warmup, including all source ranges
and generated text. Only the serial number and timing are outside this
comparison. Keep the lifetime memory check in addition to all windows.

The [independent checks](../../benchmarks/batch.py) exercise the grammar
and tokens, MIR, source judgments, derivations and emission origins.
The S03 reference predates the general symmetry method. This fixture
extends it with a single local equality premise and checks that the
conclusion reverses exactly that equality. A hash restricts the Lean
connection to the reviewed compiler output. Separately check all 100
declarations against hand-written Lean families, including types,
bodies, instances, dependencies and axioms. For set inclusion, Mathlib's
`Set.Subset` has a strict-implicit element binder. Natural-number
reflexivity uses `rfl`. Keep the negative controls with an explicit
element binder and an `Eq.refl` proof, even though the two alternative
proofs establish the same propositions. A benchmark record never grants
a manuscript a verified status.

## Theorem lookup

Use the same [100 typed goals](../../benchmarks/goals.py) in both
directions of comparison. There are ten laws, five argument patterns
including a product and two domains, ℕ and ℝ. Each session starts
with an extra warmup on the first goal. Retain the inputs, the 101
responses, all memory windows, the lifetime check and the process exit.
Apply the resident accounting requirements above.

```sh
cargo build --offline --locked --release --example batch_probe
python3 -m unittest -v tests.test_lookup
python3 -m tests.performance_lookup "$PREFIX"
python3 -m benchmarks.batch "$DELEGATION" "$LOCAL_OUTPUT" --workload local
python3 -m benchmarks.semantic "$PREFIX" "$DELEGATION" "$SEMANTIC_OUTPUT"
```

Only the last two commands collect observations on a dedicated runner.
The client pins the entire ordered UTF-8 source list. Its local clock
covers the production Rust search on one open manuscript, including
typed resolution and candidate construction with a 1,024-unit budget.
Check each source revision, open hole, typed goal, context, candidate
order, arguments, premises and missing evidence against the N01 oracle.

The [Lean driver](../../benchmarks/semantic.py) invokes the installed
private worker with its pinned package paths. Only the reviewed
hand-written Lean declarations may reach this low-level connection.
Check the handshake, fresh IDs, audits, exact unused-variable warnings,
contexts, goals, candidate signatures, terms and remaining obligations.
Require the intended lemma even where other candidates also apply.
For example, in ℕ, unfolding multiplication reduces `x * 1` to
`x.mul 0 + x`. The alternative using commutativity must remain distinct
from `mul_one x`. No candidate carries verified status.

Use the worker's monotonic `timingsNs.search` for the 32-unit semantic
search. It includes candidate construction and result assembly. Keep
the enclosing transport time for each request. The worker checks the
original declaration and its audit outside the search interval. All
audit failures invalidate the observation. Never subtract a separately
estimated audit cost or count the surrounding verification as a lookup.

## Single-declaration translation

Use `examples/larger.lath` and the hand-written `examples/larger.lean`.
Check the reviewed source digests before any worker call with these
inputs. The intended witness is `x + 1` and the strict inequality uses
`lt_add_one`. Elaborate the original Lean declaration in a separate
installed process before starting the series. Compare the checked type,
proof body, instances, dependencies and axioms against this independent
original in each direction. Preserve the full import, replay and audit.
A retained source or successful text reconstruction alone fails.

```sh
python3 -m unittest -v tests.test_translation
python3 -m tests.performance_translation "$PREFIX" "$CONTROLS"
python3 -m benchmarks.translation "$PREFIX" "$DELEGATION" "$FORWARD" --workload forward
python3 -m benchmarks.translation "$PREFIX" "$DELEGATION" "$REVERSE" --workload reverse
```

Use fresh output paths. The first two commands perform functional checks.
The latter two require the qualified offline runner and separate warm
sessions. Use the same resident memory procedure as above. Capture the
whole worker tree through the last endpoint audit, including the memory
used for every phase outside the conversion clock.

The [build helper](../../benchmarks/translation_build.py) extracts the
exact commit in a disposable tree. It checks the original file hashes
and inserts only monotonic clock readings at unique reviewed source
lines. The [client](../../benchmarks/translation_probe.rs) invokes the
ordinary natural conversions with the default 512-unit budget and the
installed private Lean executable and imports. Keep the executable
digest, instrumented file digests, raw phase offsets, enclosing transport
times, all evidence and memory records. The client is a release-profile
development build. It is never installed. The installed CLI and its
sources remain unchanged. Changes to the measurement boundaries or
measured source require review.

* Forward time sums three disjoint intervals. Count input processing
  through the start of independent baseline capture, derivation through
  emission, and completion plus presentation through the start of
  reverse import. The original baseline and endpoint checks execute
  in the same invocation, outside those intervals.
* Reverse time starts before the original Lean import and ends immediately
  before verifying the proposed Lath text. It includes original
  elaboration, dependency analysis and construction of the reading.
* Require the complete ordered event sequence through final verification,
  including the original checks in the forward direction. Reject repeated
  proposals, missing phases, stale worker IDs, changed manuscripts,
  conditional verdicts and incomplete evidence. Do not retry failures.
  Retain one warmup and 100 subsequent responses per direction.

## Cold project checks

The [project collector](../../benchmarks/project.py) requires all 50
logical modules, both physical copies of Base and exactly 1,000 claims.
Run the functional controls before moving to the dedicated reference
runner. The final command needs its own fresh output path with space for
20 complete raw project reports, the original Lean reports and lock
records. A 40-claim development control alone produced over 100 MiB.

```sh
python3 -m unittest -v tests.test_public_project tests.test_project_evidence
python3 -m tests.performance_full_project "$PREFIX" "$PROJECT_CONTROLS"
python3 -m benchmarks.project "$PREFIX" "$DELEGATION" "$PROJECT_OUTPUT"
```

The live control performs one installed verification on two modules
with a cross-module citation. It also checks the full diamond locks
and the complete independent Lean reference. It gives no credit for
an installed 1,000-claim verification. Only the final command collects
the full cold series. Prepare the approved dependency locks before
launch. Compare each package identity, lock bytes, path, manifest,
environment and source revision. The linking result has no proof status.

For every sample start a new installed `lath verify` process on the
unchanged root. Include startup, the entire locked verification, JSON
output and exit. Use a fresh leaf for all descendants as in the cold
CLI check. Preserve the 600-second process deadline and the section C
180-second p95 and 8 GiB peak limits. A timeout fails the series.

The [independent reference](../../benchmarks/project_evidence.py)
uses five hand-written Lean proof families and a separate dependency
table, including both sides of the diamond. Process 100 new declarations
at a time with the required predecessors. Check any repeated originals
again. The specification parser supplies exact UTF-8 item boundaries
including terminating line breaks. Derive the projected names, sources,
references, ranges and origins from the public manuscripts. Verify
each projected proof against the original, both live endpoints, the
axiom and closure inventories and all four stage summaries.

The validator decodes individual claims in the installed serializer's
sorted order from a read-only mapping. It requires every expected key
exactly once, checks the remaining envelope and restores dependency
order to validate fresh worker IDs. Keep the session identities and
require a new session per launch. Compare the snapshot, graph digest,
claim count and stage digest across cold launches. A changed wire format
requires review before collecting new observations.

## Linked proof edits

Use dedicated output directories. The two collection commands require
the approved offline runner. Plan for both a resident and a clean serial
response for every input, including warmup. At several GiB each this
can require over a terabyte for both series. Preserve every response.

```sh
python3 -m unittest -v tests.test_linked tests.test_project_evidence
python3 -m tests.performance_linked "$PREFIX" "$LINKED_CONTROLS"
python3 -m benchmarks.linked "$PREFIX" "$DELEGATION" "$LEAF" --workload leaf
python3 -m benchmarks.linked "$PREFIX" "$DELEGATION" "$DEPENDENCY" --workload dependency
```

The live control uses four declarations in four local modules. It checks
one leaf edit and one upstream edit with a single client. It also tries
a false goal against the populated cache and a changed lock. This is
a functional control only. The collection commands each use a new
process, a complete warm build and the 100 public edits described above.

### Development client

The [builder](../../benchmarks/linked_build.py) extracts the exact Git
revision into a new directory. Three reviewed Rust source hashes guard
the only extensions. Append the development session module, access to
the ordinary service's unit construction and a call to the existing
per-declaration proof checker. Build with the locked offline release
profile. Copy the pinned Lean objects into the disposable tree and run
the installed private Lean executable. Record the source and binary
digests. Only the development executable prepares the locks it consumes.
Verify the entire environment against the installed pin, allowing the
exact measured client digest in the compiler field. Never substitute
one host's lock for another's.

The [session](../../benchmarks/linked/project.rs) is specific to fully
verified, unconditional public inputs. It supplies no project certificate
and makes no change to the installed host or the A03 editor API.
Reopen and recheck the locked project, Lean environment and worker
on every call. Rebuild the module graph, paper metadata, declaration
catalog, origins and projections. Reuse requires the same environment,
settings, manifest, lock, dependency files, resources, file inventory,
module order, module and searched import fingerprints, resolved unit,
declaration position, identity and exact projection. A changed module
invalidates all its declarations and every importing module transitively.
Check the private seal over the key and complete serialized claim on
each hit. An entry with a mismatched seal must be verified again.

For each miss require the ordinary completion checks, independent
correspondence, ordered kernel exchanges, matching inventories and
axiom policy before retaining a record. Bound the aggregate stored
claim bytes to 4 GiB. A storage failure aborts the operation. This
internal bound gives no evidence of compliance with the separate
8 GiB whole-process-tree limit. Do not publish partial results or
retain entries from a failed call.

### Collection and comparison

Time the complete synchronous library call with Rust `Instant` after
the public edit is on disk. This includes locked capture, verification,
cache validation and publication of all claim bytes in memory. Record
the enclosing request and output time separately. Use the resident
memory procedure through the last response byte. Start a new process
and worker for every clean serial comparison, outside the edit clock,
with its own fresh leaf and memory record. Reject timeouts, incomplete
or extra records, input changes and memory failures. Never retry a run.

The [comparison](../../benchmarks/linked_evidence.py) requires the exact
ordered recheck and reuse lists. Require an unchanged byte digest for
every reused record and strictly increasing worker IDs for new evidence.
Check every claim in both results against the appropriate independent
Lean originals, including dependencies, proof terms, origins, instances
and axioms. Compare the entire linked receipt and all claim fields.
Only the validated request IDs and timing counters in the four worker
exchanges may vary. Keep those fields in the raw data. Fail the series
on any disagreement or replay. Each collector is a development tool.
Its inclusion in a reviewed qualification plan remains outstanding.

## Complete public sequence

After runner approval use one empty destination outside the checkout,
with space for all the raw responses described above. The destination
must not yet exist. Run from one clean, provisioned revision with no
competing work. The supervisor uses a single thread and a separate
delegation from its own group.

```sh
python3 -m unittest -v tests.test_performance tests.test_section_c
python3 -m benchmarks.performance "$DELEGATION"
python3 -m benchmarks.section_c "$PREFIX" "$DELEGATION" "$PUBLIC_RUN"
```

The [supervisor](../../benchmarks/section_c.py) invokes the existing
drivers in section C order, waiting for each process tree to finish.
The initial probe rejects a reported CPU quota below four cores or
an affinity mask without four distinct physical package and core
identities. It cannot establish exclusive use, the physical machine
behind a virtual CPU, a fixed frequency policy, SSD placement or
available RAM. The runner operator must document those conditions
and confirm accounting equivalence on the actual kernel.

Keep the session, progress, environment and workload records together.
The reducer uses the checked observations returned directly by the
drivers. It cannot import a prior run. Cross-check their identities,
raw log order, warmups, measured intervals, memory peaks and individual
summaries. Require 1,080 observations across 13 workloads, including
both worker clocks. The semantic capabilities response and all warmups
stay outside the 1,110 timing values. Keep every failure. Never resume
a partial run, remove a failed sample or retry automatically.

The final inventory checks the retained transcript and log digests
after measurement. Preserve the inventory and its own digest separately.
Hashing can require a complete additional read of the large project
transcripts. Inspect changes against the same workload pins on the
previous revision. Report any regression independently of the hard
limits. A complete public run supplies development evidence for review.
Registration, an approved machine and a separate signed evaluation
remain required for the corresponding release decisions.

Require the complete file inventory when closing the sequence. Record
the small supporting files at the end of each workload. These include
startup packets, batch inputs, exit and lifetime counters, instrumentation
identities, locks, direct Lean originals and fresh serial error streams.
Keep empty error streams as files. Check the serial control memory bound
for the warmup and every measured edit. Check progress against the
records written by the supervisor. Fail on missing, additional, linked
or changed files before producing the summary. The checksum list
includes the final summary and excludes its own bytes.
