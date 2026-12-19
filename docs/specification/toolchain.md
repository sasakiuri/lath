# Unified Lath toolchain

Use the [installed Rust command](../release/contracts.md) and [proof service](service.md) for P0 operations. The [Python CLI](../../lath/__main__.py) is a migration oracle. The [ledger](../milestones/tasks.toml) records delivery and optional scope.

## One command surface

Run `lath COMMAND`. Use one [project configuration and lock](project.md) across all commands. A standalone manuscript works with defaults after provisioning. An invalid project cannot silently fall back to standalone mode. CLI, editor and agent requests for the same immutable snapshot must resolve the same names, goals, evidence, diagnostics and verdicts. Use the shared compiler services in the [architecture](../architecture.md) offline. Keep the [independent comparison](../adr/0002-semantic-preservation.md) separate from production lowering.

In the tables, *target* is a file or project, *step* is a file, declaration and unique step selector (`s1`, `?name` or `line:8`), and *revision* is the SHA-256 of the exact input bytes. Pin the project snapshot as well for project edits. Commands are read-only except for the writes listed. Send generated text to stdout by default. Place transient compiler output in isolated scratch space. Never execute unapproved project scripts or imported code.

| P0 command and input | Required output for success | Permitted writes | Example failure |
| --- | --- | --- | --- |
| `init` directory | Paths and digests of new project files | Create manifest and lock without replacement | `project.exists` |
| `build` project | Ordered compilation results and generated artifact digests | Derived output directory, lock only with explicit `--lock` | `package.lock_mismatch` |
| `check` target | Complete local syntax, resolution, typing and obligation checks | None | `type.mismatch` |
| `verify` target [`--against` original] | Unconditional verification of the original mathematics with complete per-declaration evidence | None | `claim.changed` |
| `format` file [`--check`] | Canonical manuscript or confirmation of byte equality in check mode | None | `format.difference` |
| `lint` target | Rule findings with no errors | None | `proof.hole` |
| `test` target | Complete passing case inventory and observations | None | `test.missing` |
| `inspect` step | Goal, local context, origins and remaining obligations | None | `step.missing` |
| `search` step | Ordered candidates, premises, residual goals and work, including an empty result | None | `step.ambiguous` |
| `prove` step | First complete candidate replayed in the original document with the full verification report | None | `proof.search_limit` |
| `explain` step | Derivation and dependencies or precise reason the goal remains open | None | `step.missing` |
| `try` step replacement | Trial result against the frozen baseline with changed obligations, dependencies and axioms | None | `proof.reason_type_mismatch` |
| `apply` step replacement `--revision` revision | Successful trial and confirmed new revision | One revision-checked step | `edit.conflict` |
| `import` Lean file | Checked natural or structured Lath and fidelity report | None | `conversion.unsupported` |
| `export` Lath file | Checked Lean and fidelity report | None | `conversion.mismatch` |
| `roundtrip` target | Both conversions, intermediate comparison and both endpoint audits | None | `conversion.mismatch` |
| `ir` file | Versioned mathematical IR and source map | None | `syntax.unsupported` |
| `doc` target | LaTeX, claim states and resolved citations and references | Derived artifacts only with `--output` | `document.unresolved` |
| `audit` target | Complete transitive dependencies, axiom use and obligations per declaration, passing policy | None | `axiom.unapproved` |
| `doctor` [project] | Tool, platform, lock and backend capability checks | None | `backend.unavailable` |
| `serve` stdin | Sequential versioned JSON Lines replies | None | `invalid_request` |
| `lsp` stdin | Language Server Protocol replies including diagnostics, highlighting, hover and formatting edits | None | `invalid_params` |
| `ci` target | All eight mandatory stages passed on one snapshot | None | `ci.incomplete` |

Build and document artifacts belong to a separate generated tree. Refuse escapes, symlink substitution and collisions with sources, locks or unrelated files. A build reports proof state separately. A local pass, generated file, diagnostic-free result or candidate never certifies a claim. Opaque retention and unsupported conversion preserve the input with its range and reason and fail checked conversion. Keep explicit applications and all four [conversion classes](README.md#p0-conversion-and-evidence) visible.

| Optional command and input | Required output for success | Permitted writes | Example failure |
| --- | --- | --- | --- |
| P1 `new` path | Initialized project | New directory and initial files | `project.exists` |
| P1 `add` local path | Resolved dependency and lock diff | Manifest and lock together | `package.cycle` |
| P1 `remove` package | Remaining dependency graph | Manifest and lock together | `package.in_use` |
| P1 `update` [package] | Reviewed local resolution diff | Lock for the selected dependency closure | `package.conflict` |
| P1 `fix` file | Classified patch preview or safe edit receipt | Safe fixes only with `--write --revision` and the expected revision | `edit.unsafe` |
| P1 `clean` project | Inventory of removed artifacts | Delete only identified Lath-generated artifacts | `project.unsafe_path` |
| P1 `bench` workload | Raw samples, environment, peaks, medians, percentiles and budget checks | None | `benchmark.exceeded` |
| P1 `watch` target | Continuous revision-tagged diagnostics and verification events | None | `watch.unavailable` |
| P2 `dev` project | Local interactive session including paper preview and dependency graph | None | `session.unavailable` |

### Results and migration

For each command, exit **0** means the requested operation succeeded as specified above. Exit **1** means a negative result such as a rejected proof, an open obligation in verification, a formatting difference or a test failure. Exit **2** signals invocation, input, configuration or revision errors. Exit **3** signals infrastructure failure, unavailable evidence, cancellation or timeout. For multiple failures use the highest applicable code and retain every diagnostic. In streams the result applies to each request or revision, with a separate process status for clean shutdown or fatal failure. A successful search can report exhaustion. Preserve conditional results with the full list of extra premises and exit 1 for an unconditional verification request. An inconclusive attempt never implies falsity.

For one-shot commands `--json` returns one UTF-8 object on stdout even on error. Keep logs on stderr. Streams use their native framing. A01 must version the schema, field types and transcripts before promotion. Keep success and error examples for every command.

- Require an integer schema version, command, integer exit code, snapshot identity, per-file revisions, ordered diagnostics and a command-specific result. Unavailable identity or result requires an explicit null and reason. Never infer success from a missing field.
- Return a stable diagnostic code, category, severity, message, original file and half-open UTF-8 byte span where available, related locations and classified suggestions. Sort by path, start, end and code. Convert ranges to negotiated editor positions at the boundary.
- For mathematical operations include the applicable declaration and step IDs, goals, contexts, proof terms or missing evidence, obligations, dependency and axiom inventories and verification state. Suggestions identify the expected revision, exact replacement range, text and review class. A JSON response and the human view must agree on scope and outcomes.
- Preserve the [reference commands](../../lath/__main__.py), argument order, selectors, `--budget`, `--expand`, `--lean-search`, `--against`, `--explicit`, `--revision`, `--draft` and `serve --timeout` in migration tests. Retain `to-lean` and `from-lean` as unverified text previews. Use `export` and `import` for checked conversions. Keep `--backend worker` and make it the distribution default. Reject requests for an unavailable legacy backend with a migration diagnostic.
- Replay legacy transcripts using the archived Python oracle. Publish a field and exit-code migration for each incompatible change, including the new envelope and infrastructure status. Preserve session v1 framing or negotiate a distinct version. Keep the Rust preview's `tokens`, `term`, `batch`, `definition` and `request` probes in differential tests. They confer no verification status.

## Formatting and edits

Use two spaces per block depth, spaces around binary operators and after commas, and explicit grouping where precedence requires it. Print `∀ x : ℝ, P x` and `f (x + y)`. Start each calculation with both endpoints and align continued relations, omitting only an identical inherited left endpoint. Normalize accepted aliases such as `<=` to `≤` and apply [preferred wording](../naming.md) only when replay preserves the exact evidence. Preserve author names, comment text and attachment, prose, Unicode, line endings and the order of formal and informal nodes. Leave unsupported matrix and tensor notation intact and diagnose it until its grammar and layout are specified.

Require deterministic output in fresh processes, byte-identical second formatting and equivalent parsed and resolved structure, including obligations, on every public example. For completed proofs also compare typed endpoints, proof evidence and audits. Refuse a proposed rewrite on ambiguity. Include CRLF, nested quantifiers, comments within chains, ambiguous aliases and an intentionally changed comparison in controls.

| Edit class | Required treatment |
| --- | --- |
| Safe Fix | Permit explicit batch application only for layout changes whose non-trivia tokens, comments, prose, binding, semantics, proof evidence and obligations are identical. Require the original snapshot, reparse and comparison. |
| Review Required Fix | Preview a specific change of reasoning, wording or proof structure. Require author selection, unchanged baseline and kernel replay with complete audits of the replacement. Show evidence and dependency deltas. |
| Semantic Change | A change to binders, types, assumptions, conclusions, definitions, axioms, import meaning or policy starts a separate author decision and baseline. Never apply as a repair. |

Return the trial report even if the proposed step fails. `try` exits successfully only for a verified trial or successful explicitly scoped draft check. An explicit `--draft` may accept a single checked step with identical unrelated obligations. Keep the entire document unverified while any holes remain. For every write recheck the revision and dependency snapshot under the supported write protocol, preserve unrelated bytes and fail atomically on conflict, cancellation or write failure. General automatic proof rewrites are outside v1.

## Diagnostic rules

Reuse checker and auditor codes at their original locations. Mandatory errors always block success where the corresponding check is required. They cannot be disabled or downgraded by source comments, CLI flags, editor settings or `[lint.levels]`. Include all verification failures, meaning changes and missing evidence even if no lint rule names them. The following catalog specifies representative mandatory codes and optional rules with default severity. Optional findings are advice about presentation or potential issues. Require a triggering and a non-triggering fixture for each rule.

| ID | Category and level | Trigger and response |
| --- | --- | --- |
| `scope.duplicate` | Scope error | A declaration repeats an existing name. Identify the conflicting declarations. |
| `scope.capture` | Scope error | A binder or step hides an active name illegally. Request a fresh name. |
| `module.capture` | Scope error | Linking a module would capture a name. Identify the module and conflict. |
| `module.cycle` | Dependency error | A module imports itself transitively. Report the cycle. |
| `package.cycle` | Dependency error | A package name recurs on its local dependency path. Report the cycle. |
| `proof.hole` | Incomplete, error | A hole or admission remains. Show the exact goal and context. |
| `proof.incomplete_dependency` | Incomplete, error | A proof uses an unfinished declaration. Show the path. |
| `proof.reason_type_mismatch` | Mathematical error | The supplied evidence has the wrong type. Show expected and actual types. |
| `axiom.unapproved` | Trust error | The closure contains an unauthorized axiom. Report the owner and path. |
| `lint.shorthand` | Readability warning | A legacy abbreviation has a preferred phrase. Preview the evidence-preserving spelling. |
| `lint.notation` | Style warning | A supported operator has a noncanonical spelling. Show its canonical form. |
| `lint.mixed_notation` | Style warning | One resolved operator has several spellings in one declaration. Show occurrences. |
| `lint.unused_variable` | Potential issue, warning | A binder has no uses in its scope, including implicit arguments. Highlight the binder. |
| `lint.unused_assumption` | Potential issue, warning | A complete proof term omits a named premise. Flag for author review. |
| `lint.duplicate_assumption` | Potential issue, warning | Two premises have identical scoped types. Show both locations. |
| `lint.redundant_step` | Readability warning | A reflexive calculation link repeats the same endpoint within a longer chain. Offer review. |
| `lint.automation` | Readability warning | A broad automatic reason hides intermediate premises. Show the reconstructed inference. |
| `lint.vacuity` | Potential issue, warning | A checked contradiction follows from the premises alone. Show that evidence. |
| `lint.procedural` | Readability warning | Consecutive explicit proof applications admit an exact declarative replay. Preview the steps. |
| `lint.library_names` | Readability warning | A proof uses multiple library names with exact mathematical reconstructions. Suggest the phrases. |

Require complete use information before reporting an unused binder or premise. Suppressing a warning never suppresses an underlying checker error. Even a redundant hypothesis is part of the original statement.

## Tests and CI

`test` runs a deterministic inventory of named cases with versioned inputs and expected outcomes. Use declared project cases or derive proof tests from declarations in a standalone manuscript. Require nonempty selection, unique IDs, complete results and the expected failure category for each negative control. Preserve seeds, input digests, expected and observed values, raw evidence and failing examples in human and structured reports. Case data never supplies executable commands.

| Test class | Required observation |
| --- | --- |
| Proof | Unchanged claim with a complete kernel proof and allowed dependencies |
| Counterexample | A checked witness and proof contradicting the stated claim in its domain |
| Property | Fixed generator, seed, case count and independent oracle with no disagreement |
| Rejection | The precise expected diagnostic at the intended stage and source |
| Round-trip | Both checked endpoints, intermediate agreement and complete fidelity accounting |
| Axiom dependency | Per-declaration transitive inventories and expected deltas |
| Semantic preservation | Independent typed comparison and detection of each meaning mutation |
| Regression | Replay of a retained failure with the specified corrected behavior |
| Performance | Predeclared workload, sample counts and budgets, raw measurements and correct outputs |

Finite tests, numerical experiments and random searches give evidence only about the tested cases. A failed search supplies no counterexample. A passing test report cannot replace formal verification or [release qualification](../evaluation.md).

`ci` checks dependency integrity, formatting, lint, compilation, verification, tests, axiom audits and unresolved obligations on one frozen snapshot. Run read-only and offline with no lock refresh, fixes or source writes. Report all eight results, including stages blocked by earlier failures. Any missing, empty, skipped, interrupted, failed or stale required stage prevents exit 0. Require byte comparisons of project files before and after CI, one injected fault per stage and identical diagnostics across CLI and service transports.

## Interactive checking

The editor and subsequent `watch` and `dev` clients consume revisioned events from the same service. On change publish **unchecked**, invalidate dependent syntax, resolution and evidence, then publish **checking**. Accept a terminal result only for the current document version and complete project fingerprint. Distinguish **verified**, **conditional**, **incomplete**, **rejected** and **unavailable**. Keep conjectures and explicit premises labeled. Discard late replies, cancel obsolete work and recheck cleanly whenever reuse is uncertain.

Reuse only approved imports in a resident Lean worker. Compare declaration-level rechecks with serial runs, including changes of instances and policy. Show obligations, dependency edges, diagnostic spans and proposed edits against the displayed revision. A live paper preview inherits these labels and cannot certify a proof. Advanced browser editing, third-party plugins, a registry and a future MCP adapter are outside v1. Any future adapter uses the same services and evidence requirements.
