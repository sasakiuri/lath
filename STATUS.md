# Development handoff

## Resume from the ledger

For feature work, resume [OpenAI and Anthropic proof reproduction](docs/milestones/formal-math.md).
Run `python3 tools/roadmap.py --features` and check the next available
OpenAI (OA) and Anthropic (RP) tasks independently. Use
`python3 -m unittest -v tests.formal_math` to replay the local examples on
a provisioned development checkout. Each upstream project keeps its own
lock and checks. The release checklist runs separately.

Read [GOAL.md](GOAL.md), [AGENTS.md](AGENTS.md) and the [master roadmap](ROADMAP.md). The [task ledger](docs/milestones/tasks.toml) is authoritative. This page records the starting audit and recovery procedure. It does not mirror live task state.

```sh
git status --short --branch
git worktree list
git branch -avv
git log -5 --oneline
python3 tools/roadmap.py
python3 tools/roadmap.py --json
python3 tools/roadmap.py --development
```

Use `make check-development` for a development verdict. Inspect the separate release checklist with `python3 -m tools.decision --final`. A complete development ledger alone gives no release approval.

Inspect In Progress and Blocked rows and their `issues` first. Check the recorded owner, base SHA, worktree, next action, failing control and evidence. Compare the actual commits and dirty paths. Keep unrelated work intact and isolate new work when ownership is unclear. For a candidate task inspect the record with `python3 tools/roadmap.py --task ID`. Check the recorded SHA with `git show --stat SHA` and read the evidence on the revision that contains it. Missing history or an unreviewed claim cannot establish a pass.

**First handoff at plan creation.** The two independent starting points were E01 (validate a passing and six bad suite reports) and S01 (ratify production judgments and fixture pairs). Use the live report on subsequent runs. No candidate, sealed cohort, accepted P1 waiver or independent release review existed at the planning baseline.

**Development and qualification.** Use public cases to develop the independent typed comparison. This keeps blind material out of development. Q04 rehearses public checks. C01 binds the [evaluation plan and split](docs/evaluation.md#freeze-before-testing) before scoring. C02 requires a separate reviewer's Lean examples and mutations for every judgment.

## Branch audit before planning

On 2026-12-13 UTC, local branches and the remote heads returned by `git ls-remote --heads --tags origin` matched. No release tags were advertised. `work` was an ancestor of `master` by nine commits. The main checkout was clean. This audit predates the roadmap commits and any further implementation work.

| Branch | Source tip at inspection | Last change |
| --- | --- | --- |
| `master` | [8e7b9c5](https://github.com/sasakiuri/lath/commit/8e7b9c50ce3015b8377f1b7bc8668623038327d7) | Mathematical naming conventions and initial release criteria |
| `work` | [3ddfad3](https://github.com/sasakiuri/lath/commit/3ddfad38cb7363b328b1de50d10692c6c76d124c) | Proof completion, verification and measurement documentation |

## What is known at the measured revision

Read the [baseline and raw evidence](docs/baseline/8e7b9c5.md) before comparing results. The [current grammar](docs/spec.md) and [proposed stable contract](docs/specification/README.md) differ.

| Observed implementation | Limits that remain |
| --- | --- |
| Python `Document`, arithmetic `Expr`, branch checker, revisioned local edits and CLI. [Syntax and proof rules](docs/spec.md) cover real and natural comparisons, restricted quantifiers, witnesses, unary definitions, one split or induction. | Rendered expressions still occur in the model. General logic, sets and structured mathematical prose require new judgments. Writes rely on POSIX locking. |
| `34f6a3b` added [MIR v1](docs/mir.md) as a typed export with binder IDs and inference origins. | Printers still use the shared document. No independent full typed source interpreter or lossless recoverable document tree. |
| `bc9ae44` and `635e759` introduced and hardened the [Lean worker](docs/protocol.md). It reuses imports, reconstructs Core graphs and audits dependencies. | The default verifier is one-shot. The optional worker rechecks whole documents. Its semantic search tries a bounded catalog on elaborated declarations. No trusted incremental result cache. |
| `34226e1` added lossless Rust tokens, arithmetic terms, unary definitions and a worker request preview. `3888b6c` added matched regression checks. | No production Rust manuscript compiler. Parser comparisons cover a shared subset only. |
| `483f7c9` added 42 [mathematical methods](docs/naming.md), explicit evidence, canonical formatting and scoped inference. The JSON service supports inspection, local search and repair trials. | Typed search is bounded. Conversion covers selected Lean syntax under one import. [Whole Mathlib files](docs/mathlib-sample.md) exceeded that grammar. There is no general decompiler, package manager, LSP or paper exporter. |
| [ADR 0001](docs/adr/0001-language-boundaries.md) documents the implementation boundaries. The [library review](docs/adr/rust-dependencies.md) covers the preview. | [ADR 0002](docs/adr/0002-semantic-preservation.md) is proposed. A complete shipping license review, native platform matrix and reader study remain outstanding. |

Use `git diff 8e7b9c5..HEAD -- lath crates backends tests benchmarks` to identify subsequent changes. Reproduce a result against its own toolchains and inputs. A later implementation commit alone cannot change a task from Implemented to Verified.
