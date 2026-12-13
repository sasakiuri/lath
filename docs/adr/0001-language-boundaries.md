# ADR 0001. Stage the transition at measured compiler boundaries

Accepted for the first migration experiment on 2026-12-13. Revisit after differential and resident-worker measurements.

## Evidence and constraints

The initial commit on `master` contained the Apache-2.0 license. The first working compiler on `work` was fast-forwarded into `master` at `3ddfad3` without changes. The [baseline](../../benchmarks/results/reference-3ddfad3.json) records that revision, the input hashes, toolchain versions and raw samples. Its original `make check` passed, including both benchmarks.

| Component | Current strength | Debt to address |
| --- | --- | --- |
| `lath/model.py`, `terms.py` | Immutable ordered claims and bounded expression trees | Relations and actions keep rendered terms. Repeated parsing loses source structure and binder identity. |
| `lath/syntax.py` | Both languages share a small, checked grammar | Parsing also lowers shortcuts and substitutes witnesses. Whitespace and comment attachment cannot be recovered from the shared model. |
| `lath/check.py`, `inference.py` | Branch-local facts, visible obligations, deterministic search | Rule signatures and structure requirements track a small library subset by hand. Scope is expressed through names. Dependencies omit most elaborator choices. |
| `lath/verify.py` | Independent type and definition checks, axiom audit, two checked round-trip endpoints | Every call starts Lake and Lean. Diagnostic and axiom parsing depends on display formats. |
| `lath/editor.py` | Revision check, statement comparison, atomic local changes | A single edit can run several full checks. Directory locking requires POSIX. Impact reports do not authorize skipping declarations. |
| `docs/spec.md`, `docs/validation.md`, `docs/evaluation.md`, `tests/`, `benchmarks/` | Published restrictions, paired fixtures and reproducible acceptance tests | Small arithmetic examples cannot predict scaling or developer productivity. The paired pilot had no failed first attempts to repair. |

For the same `strict_bound` input, median in-process parsing took 0.171 ms and local analysis 0.356 ms. A fresh verification took 5.309 s and edit plus full recheck took 5.513 s. The empty Lake/Lean control took 1.965 s and the import control 3.507 s. These stages overlap. The host was shared, with three samples per stage. The measurements justify investigating environment reuse before optimizing the parser.

## Decision

* **Rust** is the intended long-term host for source tooling, orchestration and bounded data structures. Start with byte-preserving syntax, expression parsing and an isolated process probe. Use a single small crate until dependency boundaries emerge. The [library review](rust-dependencies.md) records selection criteria and licenses.
* **Lean 4** owns elaboration, unification, definitional equality, universe and type-class resolution, environment queries and kernel acceptance. Keep version-sensitive code behind a versioned process adapter. Candidates are proposals until independently checked. Target Lean 4.19.0 and the Mathlib revision in `lake-manifest.json`.
* **Python** remains the executable reference for the language, editor and verification policy. Keep paths stable for reproducible comparisons. Freeze each migrated feature only after parity, then retire duplicate production paths. Retain fixtures and an archived reference revision.
* **Lath** remains the language of mathematical examples and future library specifications. Its high-level representation can retain structure lost in an elaborated proof.

Keep formal verification independent of learned models. Preserve ordered definitions, binders, assumptions and goals in comparisons even if an analysis can recognize alpha-equivalence. A local success or a backend candidate never bypasses kernel and dependency checks.

## Alternatives and consequences

| Option | Benefits | Cost and decision |
| --- | --- | --- |
| Keep the entire stack in Python | Low migration risk, easy experiments | Retain for reference. Reassess maintainability and source-tool costs on larger inputs. |
| Move everything to Rust | One host for tools, explicit memory management | Reject a wholesale rewrite. Reimplementing Lean semantics creates an additional trust boundary and misses the measured startup cost. |
| Implement the entire stack in Lean | Direct access to elaborated expressions | Keep Lean focused on semantics. Editor, packaging and process management would inherit version-sensitive APIs. |
| Embed Lean through FFI | Could reduce data transfer | Defer until measured serialization dominates. Isolation simplifies cancellation and versioning. |

A process interface adds framing, startup and memory costs. Reuse only the immutable imported environment initially. Every request must have a fresh namespace and command state. Measure cold latency, repeated latency and peak memory separately. Retain a one-shot verifier for comparison and explicit recovery. No implicit retry may turn an incomplete audit into a success.
