# Conditional scope review for v1

Read the [task ledger](../milestones/tasks.toml) for the disposition
of each task. The table records the impact of keeping these six
extensions outside the supported surface and what would warrant a new
review. The owner is the maintainer role responsible for that follow-up.
Codex performed this development scope review. It supplies no independent
audit, platform approval or signed release decision. Carry the table
into the candidate decision packet.

| Task | Owner | Reviewer | Impact | Mitigation | Reopen when |
| --- | --- | --- | --- | --- | --- |
| O01 | Language maintainer | Codex | No user-defined structures, general dependent binders or general extensionality. | Use typed parameters, the closed catalog and explicit pointwise claims when they express the intended theorem. Keep other claims in Lean. | Scope, ambiguity, instance and lowering fixtures have separate typed Lean targets and mutations. |
| O02 | Proof methods maintainer | Codex | No general rewriting, substitution engine, simplification procedure or arithmetic certificate language. | Name intermediate results and give explicit evidence within the admitted fragment. Leave unresolved steps visible. | Each additional method has a bounded evidence contract, kernel replay and wrong-premise controls. |
| O03 | macOS port maintainer | Codex | No supported macOS arm64 binary. Cross-compilation cannot validate file operations or cancellation. | Run the Linux x86-64 workflow on its native target. | Native runners can exercise the pinned toolchain, file locking, cancellation, the entire suite and equivalent resource accounting. |
| O04 | Windows port maintainer | Codex | No supported Windows x86-64 binary. The current filesystem and process controls require Linux. | Use a native Linux x86-64 host and preserve original UTF-8 source bytes. | Native Windows atomic replacement, Unicode path, cleanup and cancellation checks and reproducible runners are available. |
| O07 | Project and editing maintainer | Codex | No new, add, remove, update, clean or fix command. Users manage local manifests and generated directories. | Use init in a fresh directory, edit manifests explicitly, review build --lock and preview format. Review any proof edit separately. | Conflict, revision, rollback and protected-path tests prove transactional changes preserve unrelated bytes, claims and evidence. |
| O08 | Editor and performance maintainer | Codex | No watch or bench command. Continuous events and user-facing comparisons have no supported contract. | Invoke explicit checks, use revision-aware editor diagnostics and keep the qualification measurements separate. | Watch reproduces all clean A03 outcomes without stale events and bench reproduces the exact timing and whole-tree memory protocol. |

All mandatory checks remain in force. A later extension needs an explicit
scope decision, updated tests and fresh evidence for every affected
contract. Optional commands in the [design matrix](../specification/toolchain.md)
do not advertise installed commands.
