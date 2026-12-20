# Autonomous development goal

The immediate goal is to [reproduce Lean proofs from both OpenAI and
Anthropic](docs/milestones/formal-math.md) in Lath. Give OpenAI's
`DaugavetModuli` and Anthropic's invariant subspace project equal priority.
Run `python3 tools/roadmap.py --features FM1` for the initial work.
Inspect `--task OA01` and `--task RP01` for the first complete lemmas.
Advance the earliest available task on each track independently. Use the
[ledger](docs/milestones/tasks.toml) for acceptance and evidence. Distinguish
the local controls, replay using the original library and full reconstruction.

For the existing v1 development checks, use the development rows in
[the ledger](docs/milestones/tasks.toml) and run `make check-development`.
Report the tested revision, remaining development work and any failures.
Keep performance qualification, reproducible installations, distribution
review and public rehearsal on the separate release checklist. Keep all
mathematical invariants and ordinary regression tests in force.

## Release-ready candidate goal

Copy the following English prompt into Goal when authorizing implementation. It describes the release boundary. Creating this plan does not start a Goal, tag a version or authorize an external publication.

```text
Deliver a release-ready Lath v1.0.0 candidate for sasakiuri/lath under ROADMAP.md and docs/release/v1.0.0.md. Preserve the mathematical meaning of each manuscript. Communicate with the user in Japanese. Keep repository content and Conventional Commits in English.

Start or resume by reading AGENTS.md, STATUS.md, docs/milestones/README.md and the relevant specification, architecture, ADR and evaluation sections. Inspect Git branches, worktrees, history and local changes. Run python3 tools/roadmap.py --json. Treat docs/milestones/tasks.toml as the sole editable task ledger. Check the actual implementation SHA and evidence before relying on any completed prerequisite. Preserve concurrent changes. Use a separate worktree when work overlaps.

Resume your own unfinished task first if its prerequisites still hold. Otherwise choose an unclaimed actionable P0 on the remaining critical path. Inspect the full record with python3 tools/roadmap.py --task ID. Record ownership, base SHA, next action and a failing control in issues. Mark In Progress only after every prerequisite is Done. Work on independent tasks in parallel when their interfaces and file ownership permit it. Avoid scope expansion. E01 and S01 bootstrap the qualification tools and specification tests. Future verification commands must be implemented and reviewed before use.

Follow docs/adr/0003-unified-toolchain.md and docs/specification/toolchain.md. Implement the shared Rust services, standalone defaults, lath.toml and lath.lock, mathematical lint, tests and read-only CI under U01–U04. Use one parser and mathematical engine for all production clients while preserving the independent specification and comparison paths. Never suppress a verification failure through settings or give a finite test result proof status. Exercise all eight CI stages on one snapshot. Keep optional and post-release features outside mandatory work unless the ledger explicitly changes.

Build one reviewable change at a time. Add positive and adversarial tests. Keep Rust as the intended production host, Python as the migration oracle and Lean as the elaborator and kernel. Prefer self-explanatory mathematics and standard symbols. Preserve proof terms, premise choices, obligations, origins, dependency and axiom evidence. Never change the original claim to pass a proof, admit a hole, conceal a dependency, execute unapproved imported code or treat missing evidence as success. Require independent typed correspondence, complete kernel checks and matching clean results before trusting incremental verification. Keep ordinary operation deterministic, offline after provisioning and independent of LLMs.

Use the task acceptance criteria and verification command. Run focused tests and the relevant repository checks, including make check-all before a release rehearsal or promotion. Validate the ledger and run python3 -m unittest -v tools.test_roadmap. Preserve failing evidence. Use separate implementation and evidence commits. Record the tested full SHA at Implemented, the reviewed command report and evidence path at Verified and the acceptance review at Done. Update issues with outstanding limits or precise restart instructions. Commit and push coherent, verified batches to master when authorized, without force or overwriting others.

Do not inspect sealed inputs during development. Follow docs/evaluation.md. Never lower a cutoff after observing results. Obtain external data, independent reviews and publication permissions through authorized channels only. Never simulate human evidence or approve your own independent review. If a gate fails, quarantine the result, reopen affected tasks, retain the counterexample and invalidate dependent evidence. Record a specific blocker and continue independent P0 work. Recompute the ledger after each change.

Continue until every P0 is Done, every P1 disposition is documented and G01 through G15 pass for one immutable reviewed candidate using the V01 closing sequence. Return the evidence index, hashes, supported platforms, known limitations and release decision. Stop before public tagging, package publication or announcements unless separately authorized. If no authorized P0 work can advance, record Blocked tasks and report the missing input, responsible party, evidence, exact next command and unblock condition. Honor explicit user pauses or cancellation. A time limit or lost context never establishes completion.
```
