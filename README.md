# Lath

Use the [Linux installation guide](docs/installation.md) for the Rust
`lath` command and pinned Lean backend. See the [v1 public reference](docs/release/contracts.md) for the language,
command examples, API, proof policy, version migration and limits.
The [test map](docs/release/coverage.md) identifies the release checks.

A declarative mathematical language designed to express formal proofs as naturally as mathematicians write them, with bidirectional interoperability with Lean.

Lath checks proof steps locally, translates the manuscript into Lean, and asks Lean to check each declaration against its stated type. Humans and tools edit the same UTF-8 files. Rechecking a proof requires no model access.

The immediate goal is to [reproduce Lean proofs from OpenAI and Anthropic](docs/milestones/formal-math.md)
in Lath. Two examples isolate the logic of [OpenAI's Daugavet example](docs/milestones/ModuliExample.lath)
and [Anthropic's invariant subspace argument](docs/milestones/InvariantCases.lath).
See the [feature roadmap](ROADMAP.md#next-feature-milestones) for planned
proof editing, Mathlib search and linear algebra. The [least squares
example](docs/milestones/research.md) shows how these features fit together.
The [long-term plan for Lean parity](docs/milestones/lean-parity.md)
sets targets for mathematical expressiveness, Mathlib coverage and
interactive proof development through v0.50.

## Writing a proof

For every real number, choose a larger one. The positivity of one explains why the witness works.

```text
theorem larger
  show ∀ x ∈ ℝ, ∃ y ∈ ℝ, x < y
proof
  take x
  choose y = x + 1
  since 0 < 1
    x < x + 1
  therefore x < y
end
```

The shorter [version](examples/semantic/clearly.lath) ends with `clearly x < y` after choosing the witness. Both versions require a proof. Search checks the types, matches expressions and premises, and builds a Lean proof term. A missing premise or an exhausted budget leaves an open goal.

For the installed executable see [Use the installed command](#use-the-installed-command). These comparison commands replay the Python reference.

```sh
python3 -m lath search examples/semantic/larger.lath larger s1
python3 -m lath to-lean examples/semantic/larger.lath
python3 -m lath verify examples/semantic/larger.lath --against examples/larger.lean
python3 -m lath roundtrip examples/semantic/reasoning.lath
```

See [how completion works](docs/completion.md) for the proof trace, library coverage and cost. Try the [algebra and order examples](examples/semantic/reasoning.lath) or the [natural embedding](examples/semantic/maps.lath).

## Naming an inference

Write the reason for a step in mathematical terms. Given `sameInput : x = y`, `totalValue : total = y + 1`, `upperBound : total ≤ bound` and `margin : bound < limit`, the [complete proof](examples/semantic/methods.lath) uses four methods.

```text
  calculation
    nextValue x = x + 1  by reflexivity
                = y + 1  by congruence
                = total  by symmetry
                < limit  by transitivity
```

The first step unfolds the definition of `nextValue`. The last combines a weak bound with a strict one. If both bounds were weak, the last step would fail. Use `python3 -m lath search examples/semantic/methods.lath next_below_limit s4` to inspect the premises and proof term. See the [method catalog](docs/naming.md#method-catalog) for the evidence each phrase requires.

## Examples

| Goal | Lath | Lean |
| --- | --- | --- |
| Combine a weak and a strict inequality | [strict_bound](examples/strict_bound.lath) | [source](examples/strict_bound.lean) |
| Choose a witness that depends on a quantified variable | [larger](examples/larger.lath) | [source](examples/larger.lean) |
| Define a real function and unfold it inside a chain | [successor](examples/successor.lath) | [source](examples/successor.lean) |
| Split a weak bound into strict and equal cases | [split_bound](examples/split_bound.lath) | [source](examples/split_bound.lean) |
| Prove a successor bound by natural induction | [step_bound](examples/step_bound.lath) | [source](examples/step_bound.lean) |

```text
theorem strict_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  calculation
    a ≤ b  by hab
      < c  by hbc
end
```

## Use the installed command

On a [provisioned Linux x86-64 checkout](docs/installation.md), choose
a fresh installation directory. Run these commands from the repository root.

```sh
make install PREFIX="$PWD/target/lath-local"
export PATH="$PWD/target/lath-local/bin:$PATH"
lath doctor --json
lath check examples/strict_bound.lath --json
lath verify examples/strict_bound.lath --json
```

The installed command runs offline. Use `verify` for a claim's mathematical
evidence. The [installation walkthrough](docs/installation.md) also covers
formatting, lint, tests, audits, project locks and read-only CI.

## Replay the Python reference

Run these commands from the repository root on Linux. Conversion, inspection, and unit tests only need Python 3.11 or later and its standard library.

```sh
python3 -m lath to-lean examples/strict_bound.lath
python3 -m lath from-lean examples/larger.lean
python3 -m lath from-lean examples/semantic/methods.lean --explicit
python3 -m lath format examples/semantic/methods.lath
python3 -m lath inspect examples/strict_bound.lath strict_bound s1
python3 -m lath search examples/larger.lath larger s1
python3 -m unittest -v
```

Verification also needs Lean 4.19.0 and its bundled Lake. The repository pins Lean in `lean-toolchain` and Mathlib in `lake-manifest.json`. The first build requires GitHub access. If you have access to the Mathlib cache, run `lake exe cache get Mathlib.Data.Real.Basic` before building to save time.

```sh
lake build Mathlib.Data.Real.Basic
python3 -m lath verify examples/strict_bound.lath
python3 -m lath roundtrip examples/strict_bound.lath
python3 -m lath roundtrip examples/larger.lean
python3 -m lath verify examples/strict_bound.lath --against examples/strict_bound.lean --expand strict_bound
python3 -m unittest -v tests.lean_integration tests.lean_reasons
```

Run `make check` for unit tests, the Mathlib build, Lean integration tests, the [paired proof pilot](docs/evaluation.md) and the [completion benchmark](docs/completion.md#evaluation). Individual targets are `make test`, `make lean`, `make pilot` and `make completion`.

`verify` and `roundtrip` read files ending in `.lean` as Lean. The importer covers a [restricted subset](docs/spec.md#4-scope-of-conversion-and-verification) including direct proof terms, `exact`, supported `calc` blocks, and specific case and induction forms. By default `from-lean` omits a library reference when search recovers the exact proof. Use `--explicit` to display backend applications with `by Lean`. The `format` command prints canonical Lath without changing the input file. Use `by automatic reasoning` for an unrestricted search on one calculation step. Setting `--budget 0` disables search, including the construction of proofs for named methods. Unsupported syntax produces an error. Conversion alone does not establish correctness.

## Inspect mathematical structure and reuse Lean

`ir` exports [MIR v1](docs/mir.md) with binder identities, typed expressions, proof steps and remaining obligations. The export is local and always unverified. The optional Lean worker returns elaborated types, selected proof bodies, dependencies and axiom audits. It requires the same pinned Lean and Mathlib as the reference verifier.

```sh
python3 -m lath ir examples/semantic/larger.lath
make backend
python3 -m lath verify examples/strict_bound.lath --backend worker --lean-search strict_bound
python3 -m lath roundtrip examples/larger.lean --backend worker
python3 -m lath serve
```

Send a [JSON Lines request](docs/protocol.md) to `serve` for each operation. EOF ends the session. The worker reuses its imported modules and checks the whole document on each request. A single CLI invocation pays the full startup cost. See the [matching benchmarks and migration plan](docs/architecture.md).

## Work on the Rust preview

The preview reads UTF-8 on standard input. Inspect a [lossless syntax tree](docs/specification/parser.md)
or trace a [typed obligation](docs/specification/lowering.md) back to the
original bytes. Use Rust 1.90.0 with rustfmt and Clippy, as pinned in
`rust-toolchain.toml`. After fetching the locked dependencies you can build offline.

```sh
cargo fetch --locked
cargo build --release --locked --offline
target/release/lath-preview syntax < examples/strict_bound.lath
target/release/lath-preview resolve < examples/step_bound.lath
target/release/lath-preview tokens < examples/larger.lath
printf '%s\n' 'x + 2 * y' | target/release/lath-preview term
printf '%s\n' 'define bump(x : ℝ) = x + 1' | target/release/lath-preview definition
```

For a hole, inspect [typed candidates and missing premises](docs/specification/theorem-index.md).
For a project, check [settings](docs/specification/project.md) and
[import visibility](docs/specification/modules.md). All these probes keep
`verified` false. The module filesystem checks require Linux x86-64.
The `request` probe emits a [Lean adapter request](docs/protocol.md#lean-adapter)
for a unary real definition. Use the [proof service](docs/specification/service.md)
for a complete manuscript. With the pinned Lean and Mathlib environment
provisioned, try the following read-only commands.

```sh
target/release/lath-preview format examples/strict_bound.lath
target/release/lath-preview test examples/strict_bound.lath --json
target/release/lath-preview verify examples/strict_bound.lath --json
```

[Formatting](docs/specification/formatting.md) prints a proposal. The
[test report](docs/specification/testing.md) compares observations with
expectations. Only the verification step can certify the whole manuscript.
Configure an [LSP client](docs/specification/lsp.md) to use the same
executable with `lsp` for diagnostics, goal hover, highlighting and
formatting. For linked files, start `lsp --root /absolute/path/to/Study`
with a locked project. A client can follow references and compare proof
status across unsaved buffers.

To read the [paper offline](docs/specification/typesetting.md), use
`target/release/lath-preview doc Study --html --output Reading`.
For a live view, launch `target/release/lath-preview dev --root /absolute/path/to/Study`
from a [preview client](docs/specification/lsp.md). A `lath/preview`
request returns the article, open goals and both directions of the
dependency graph for the requested snapshot. Clear old results when
the snapshot changes or checking stops.

Use the Python CLI for the [reference grammar](docs/spec.md).

Run `make check-development` to check the development milestones and ordinary regressions. Performance measurements, independent builds, installation and public qualification belong to the separate [release checklist](ROADMAP.md#release-checklist).

Run `make migration` to test the worker, Rust preview and comparisons across all three languages. Run `make check-all` to include the reference tests and proof benchmarks. The [public evidence guide](docs/evidence/README.md) describes the additional qualification suites.

## Repair a single step

These commands introduce the error `a < b  by hab` on line 8 of a temporary copy, test a repair, and restore the original step. Steps are numbered `s1`, `s2`, and so on within each declaration. You can also address a named hole such as `by ?first` using `'?first'`, or use a one-based source location such as `line:8`.

```sh
draft=$(mktemp)
sed '8s/≤/</' examples/strict_bound.lath > "$draft"
python3 -m lath inspect "$draft" strict_bound s1
rev=$(python3 -m lath inspect "$draft" strict_bound s1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["revision"])')
python3 -m lath try "$draft" strict_bound s1 'a ≤ b  by hab' --revision "$rev"
python3 -m lath apply "$draft" strict_bound s1 'a ≤ b  by hab' --revision "$rev"
python3 -m lath verify "$draft" --against examples/strict_bound.lath
cmp "$draft" examples/strict_bound.lath
```

- `inspect` returns the goal, variables, assumptions, witnesses, open obligations, and diagnostics as JSON. `search` looks for matching assumptions, [built-in rules and earlier lemmas](docs/reasons.md). It reports inferred arguments, evidence, and any missing premises. Each candidate starts with `verified: false`.
- `try` checks the proof before and after the edit without writing to disk. By default, `apply` writes only if the SHA-256 digest of the entire file matches the requested revision and every declaration verifies after the edit. It preserves trailing comments and line endings. When several holes remain, add `--draft` to both commands. Lean then checks the selected step separately under its local assumptions. Other obligations must remain unchanged. Check `stepAudit.verified` for that result. The entire manuscript still has `verified: false` until the last hole closes.
- `verify --against ORIGINAL` compares two documents, including a Lath file against a Lean original or vice versa. It compares definition bodies as well as signatures. Automatic proofs include `generatedLean` and `lean.expansions`. Add `--expand NAME` to see the Lean proof term or definition with implicit arguments made explicit in `lean.expanded`. Standalone `verify` takes the current statement as its baseline. Keep a separate original to detect earlier changes to the claim.
- `verified` gives the overall verdict. Inspect `statementPreserved`, `obligations`, `lean.status`, `lean.axioms`, and `lean.unapproved` for details. If either list of axioms is unavailable, `axiomDelta` is `null`. `roundtrip` reports separately whether the statement, definition bodies, proof structure, line comments, source text, and axioms survived conversion.

Exit codes are 0 for success, 1 for unsuccessful verification, and 2 for syntax errors, I/O errors, or revision conflicts. Input errors go to standard error. A successful query can still describe an incomplete proof. With `--draft`, exit code 0 can mean that only the selected step passed its audit.

## Further reading

- [Language design, supported grammar and trust boundary](docs/spec.md)
- [Naming conventions, proof methods and readability audit](docs/naming.md)
- [Master roadmap to v1.0.0](ROADMAP.md), [development handoff](STATUS.md) and [Goal prompt](GOAL.md)
- [Language choices and technical debt](docs/adr/0001-language-boundaries.md) and [Rust library review](docs/adr/rust-dependencies.md)
- [Contributor guide](AGENTS.md)
- [Using equality, finding a reason and supplying missing premises](docs/reasons.md)
- [Case splits and induction](docs/branches.md)
- [Original acceptance results and repair transcript](docs/validation.md)
- [Paired evaluation with replayable submissions](docs/evaluation.md)

Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) for changes to this repository.
