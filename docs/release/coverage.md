# Public requirement and test map

Each row covers the **whole** acceptance field of its P0 ID, including
negative controls. Read the exact command and required evidence with
`python3 tools/roadmap.py --task ID`. The [ledger](../milestones/tasks.toml)
is authoritative. The checks below name the owning suite and where its
results enter the [release decision](v1.0.0.md). A suite assignment
is a test obligation. It makes no assertion about execution or success.

For a public runner module the [registry](../../tools/qualify.py) fixes
the ordered cases, inputs and executables. A task ID in the suite column
names the corresponding qualification command in the ledger for a later
rehearsal or review. It remains a requirement even where a runner or
external evidence is unavailable. Missing suites must prevent rehearsal.
B01 through B03 are anchored to the [baseline](../baseline/8e7b9c5.md).

| Task | Suite | Observation | Gates |
| --- | --- | --- | --- |
| B01 | make check-all | Reference, worker and differential toolchains | G03 |
| B02 | pilot, completion, vocabulary | Paired statements, evidence, wording and aliases | G03 G13 |
| B03 | architecture, worker, syntax | Raw reference samples and unavailable measurements | G09 |
| E01 | tools.test_roadmap | Suite integrity, complete inventories and bad report controls in tests.test_qualification | G03 G15 |
| S01 | tests.test_specification | Production, typing and scope fixtures in the closed fragment | G02 G07 |
| S02 | tests.qualification_mir | Stable identities, lossless data and typed node projections | G02 G07 |
| S03 | tests.qualification_scope | Binding, substitution, capture and obligation controls | G02 G05 |
| K01 | tests.qualification_backend | Trust level, worker lifecycle, corruption and contamination | G02 G05 G08 |
| K02 | tests.qualification_correspondence | Independent typed interpretation, instances, casts and mutations | G02 G05 |
| K03 | tests.qualification_audit | Complete dependency and axiom inventories including hidden use | G02 G05 G06 |
| R01 | tests.qualification_parser | Lossless parsing, Unicode recovery and malformed sources | G03 G05 G07 |
| R02 | tests.qualification_lowering | Scoped resolution and independent graph comparisons | G02 G05 |
| R03 | tests.qualification_rust_worker | Rust requests, real worker restarts and failure handling | G03 G05 G08 |
| R04 | tests.qualification_explicit | Explicit proof construction and differential replay | G02 G03 G06 |
| N01 | tests.qualification_search | Theorem and premise lookup with bounded deterministic ordering | G02 G07 |
| N02 | tests.qualification_derivations | Logical and algebraic evidence and wrong-premise controls | G02 G05 |
| N03 | tests.qualification_completion | Frozen claims, missing premises, search budgets and replay | G02 G05 G13 |
| T01 | tests.qualification_import | Inert syntax checks, approved environments and unsupported input | G04 G05 |
| T02 | tests.qualification_conversion | Both endpoints, structured evidence, explicit fallback and retained bytes | G02 G04 G06 |
| T03 | tests.qualification_readings | Natural reconstructions, exact proof dependencies and boundary counts | G04 G13 |
| U01 | tests.qualification_settings | Shared defaults, invalid settings and mandatory policy | G05 G07 G11 |
| P01 | tests.qualification_modules | Name resolution, export restrictions and graph cycles | G02 G05 G07 |
| P02 | tests.qualification_packages | Local locks, dependency closure, relocation and conflicts | G05 G07 G08 G11 |
| P03 | tests.qualification_project_conversion | Complete project round trips and altered dependencies | G02 G04 G06 |
| D01 | tests.qualification_paper | Linked formulas, citations, source ranges and claim identity | G07 G13 |
| D02 | tests.qualification_typesetting | Typeset paper, claim labels and offline bibliography | G11 G13 |
| A01 | tests.qualification_service | v2 requests, migration, typed proof results and errors | G07 G11 |
| A02 | tests.qualification_repairs | Trial, revision, baseline and atomic edit controls | G02 G05 G07 G08 |
| A03 | tests.qualification_incremental | Clean comparisons, stale results and fault injection across edits | G05 G09 |
| A04 | tests.qualification_editor | Reformatting, highlighting, positions and LSP cancellation | G07 G11 |
| U02 | tests.qualification_lint | Per-rule controls and suppression boundaries | G05 G07 |
| U03 | tests.qualification_mathematics | Nine mathematical test classes and complete inventories | G03 |
| U04 | tests.qualification_ci | Command transcripts, eight CI stages and read-only snapshots | G03 G07 G11 |
| A05 | tests.qualification_distribution | Relocated host, private Lean, installed workflows and archived oracle | G07 G11 |
| Q01 | tests.qualification_contracts | Normative documents, P0 trace, P1 scope and installed examples | G01 G07 G13 |
| Q02 | Q02 | Public C twins, timing tails, full-tree memory and serial comparison | G09 |
| Q03 | Q03 | Two clean installs, notices, reproducibility, paper and offline workflows | G08 G10 G11 G12 |
| Q04 | Q04 | Full public rehearsal, signed prospective plan, substitutions and split disjointness | G03 G15 |
| C01 | C01 | Immutable candidate identity, independent native builds and installed payload | G08 G10 G11 G15 |
| C02 | C02 | All A controls, separately authored Lean targets and mutations per judgment | G02 G03 G04 G05 G06 G08 |
| C03 | C03 | Complete B studies, denominators, token accounting and paired scores | G13 |
| C04 | C04 | Frozen native C distributions, tails, memory and clean equivalence | G09 |
| C05 | C05 | Independent signed audit, rights, trust boundary and outstanding findings | G12 G14 |
| V01 | V01 | All fifteen gates, common identity, decision, release notes and rollback | G01 G15 |

Apply all ten [vetoes](v1.0.0.md#invariants-with-veto-power) across the
matrix. Every command still requires its full acceptance review. A public
development replay cannot replace the independent judgments, signed
prospective plan, human studies or native performance runs.
