# Public performance controls

Use the [section C workload and limits](../evaluation.md#c-performance-and-memory)
unchanged. These are development controls for Q02. Keep the sealed cases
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

The last command only reads local Linux limits. Exit 3 indicates an
observed obstacle. Even an empty obstacle list needs operator confirmation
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
complete Q02.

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
