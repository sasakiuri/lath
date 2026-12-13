# Working on Lath

Lath lets mathematicians state the argument in mathematical terms. Every completed proof must have a corresponding kernel-checked Lean proof of the intended statement. Humans and agents use the same language, diagnostics and verification rules.

## Where to change things

- Start with [the specification](docs/spec.md) and [architecture](docs/architecture.md). Keep examples, code, documentation and Conventional Commit messages in English.
- In `lath/`, `syntax.py` parses and renders both supported grammars. `model.py` holds ordered documents. `terms.py` parses bounded expressions. `check.py` manages proof contexts and obligations. `rules.py` and `inference.py` resolve reasons. `mir.py` exports the versioned mathematical representation.
- `verify.py` owns the baseline, conversion checks, kernel calls and axiom policy. `backend.py` handles the Lean session. Keep Lean-version-specific APIs under `backends/lean/`. Use Lean for dependent typing, unification, instance synthesis and definitional equality.
- `editor.py` owns revision-checked changes. `server.py` serves in-memory requests. `__main__.py` exposes the CLI.
- `crates/lath/` is a Rust preview. Compare new functionality with the Python reference before switching a caller. Keep the locked dependencies small and review licenses when changing them.

## Invariants

- Compare ordered declaration names, binders, types, definitions, assumptions and goals with the original. Never repair a proof by rewriting the task, adding assumptions or turning unfinished dependencies into axioms.
- Keep holes, exhausted search, failed checks and unavailable backends explicit. Candidates, local checks and draft steps cannot certify a document. Never insert `sorry` or `admit` to complete a proof.
- Require complete per-declaration evidence. Preserve the axiom policy and check both endpoints of conversions. Treat missing evidence as a failure. Never reuse a previous request's declarations or verdict.
- Bound search and keep candidate order deterministic. Run ordinary compilation and verification offline after provisioning dependencies. Preserve comments, Unicode and line endings during local edits.

## Checking a change

Run the focused test first, then the relevant suite from the repository root.

| Command | Scope |
| --- | --- |
| `make test` | Python standard-library unit tests |
| `make check` | Reference compiler, pinned Mathlib, Lean integration and proof benchmarks |
| `make worker-test` | Live Lean adapter and round trips |
| `make rust-test` | Formatting, Clippy, locked tests and Python differential checks |
| `make check-all` | All of the above plus Rust-generated requests checked by Lean |

For a grammar or semantics change, update the specification and paired examples. Add positive and negative cases, including altered assumptions or goals, and test both conversion directions. For a schema change, document compatibility and version incompatible changes. For performance claims, record inputs, revisions, environment and raw measurements. See the [measurement procedure](docs/architecture.md#reproducing-measurements).
