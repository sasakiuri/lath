# Typesetting manuscripts

## Generating an article

```sh
lath-preview doc Main.lath
lath-preview doc Main.lath --json
lath-preview doc Study --output Generated --json
```

Use a standalone Lath file, a file in a locked project or a locked project
directory. A project selection renders the root package in dependency
order. A standalone article has an isolated namespace named `Projection`
unless the manuscript declares a module. It may refer to its own private
definitions. It exports no package signatures. Explicit imports, exports
and bibliography bindings require a project. The same parser, typed
graph, renderer and per-claim proof checker serve both modes. The command
never grants approval to an axiom.

By default the CLI prints LaTeX. With `--json` it returns the
[service envelope](service.md) and the full article record described
below. The service uses `snapshot` for the input receipt and
`paperSnapshot` for the renderer's snapshot. They coincide for standalone
files. The `revision` identifies the selected file or, for directory
requests, the project snapshot. The `texSha256` field hashes exactly
the UTF-8 bytes of `tex`. The `lockSha256` field is null for a standalone
manuscript. Check `state` and `verified` for the printed declarations,
then inspect `claims` for individual results, including any dependencies.

Exit 0 means the article was generated. An incomplete proof, a conjecture
or an unapproved axiom keeps its label and cannot receive verification
credit. Unresolved references, invalid input and unsafe destinations fail
with exit 2. Unavailable verification or revoked evidence prevents
publication and returns exit 3. No generated text is executed.

Only the CLI option `--output DIR` publishes a file. Provide a new directory
name under an existing parent. On Linux x86-64 the publisher pins that
parent without following symlinks, stages a private directory with a single
`article.tex`, checks its identity and bytes, then installs the directory
using a no-replace rename. It rejects an existing destination, including
an empty directory, a symlink or an ASCII case alias. Paths cannot use
dot components, project metadata, source file names or Git internals.
A root package can contain the generated tree. A dependency pinned by
an enclosing lock cannot, since adding a file changes its inventory.
Configured bibliography and test paths are also protected. No manifest
or lock is created or refreshed. The response includes
`output: {"file":"article.tex","sha256":"…"}` after publication.
Otherwise `output` is null. Clients using the service protocol cannot
request filesystem publication.

## Offline reading view

Use `--html` to read the same checked paper in a browser. The local
command prints one self-contained UTF-8 document. To save it in a new
directory with the same publication checks as TeX, use

```sh
lath-preview doc Study --html --output Reading
```

Open `Reading/article.html` locally. All links stay within the document.
Native MathML, inline styles and the manuscript text work offline without
scripts, external fonts, a TeX installation or a running server. A content
security policy blocks external resources. The generated source excerpts
and proof steps can contain private manuscript material. Share them only
with readers who should see that source.

Tab to the skip link or a contents entry and press Enter to move focus.
Each theorem links to its hypotheses, proof when present, bibliography
when bound and original source. Each excerpt links back to its display.
The view keeps visible focus indicators, textual status labels and the
names of any conditional premises. A display equation carries no verdict.
The same rules for unavailable evidence and dangling paper links apply
to both formats.

With `--html --json` the CLI returns the usual TeX article and adds
`html`, `htmlSha256` and `htmlRanges`. The arrays `htmlRanges.items`
and `htmlRanges.formulas` give half-open UTF-8 byte ranges in HTML in
the exact order of `items` and `formulas`. For each formula the range
selects its MathML element with the original TeX annotation. The array
`htmlRanges.sources` records an item index, logical path and the
`generated` interval of its escaped source. Decoding HTML entities
recovers the original source interval, including carriage returns.
`--output` records the filename and digest of the chosen artifact.
Without `--html` the CLI and existing service requests retain their
original response shape.

The Rust `paper::render_html` entry point provides the paired views for
a locked project, with the same worker and premise approval arguments
as `paper::render`. A draft with no live backend retains its unavailable
labels. Run `python3 tools/qualify.py run O05` after building the release
binary and `paper_probe` example. The keyboard checks use Chromium and
the Python Playwright package with networking and document scripts
disabled.

## Locked rendering API

The [Rust renderer](../../crates/lath/src/paper.rs) produces a LaTeX article
and an inspection record for one [locked local project](project.md). Its
inputs are the project root, an optional live worker and a trusted list of
approved premises. No document can supply its own verdict, policy, executable
or TeX preamble. Rendering writes no file and starts no external process.

```rust
use lath_preview::{paper, worker::Worker};
use std::{path::Path, time::Duration};

let root = Path::new("Study");
let mut worker = Worker::start_provisioned(Duration::from_secs(180)).expect("pinned Lean");
let article = paper::render(root, Some(&mut worker), &[]).expect("linked paper");
let draft = paper::render(root, None, &[]).expect("linked draft");
assert_eq!(draft["verified"], false);
```

Both calls require the provisioned distribution on Linux x86-64.
The live worker retains its original environment checks from before launch.
A development worker opened with `Worker::start` cannot establish what Lean
loaded at startup and produces an unavailable draft. Pass
`None` to request a draft without Lean replay. An invalid project, a
changed installation or a broken reference still fails the request.

## Example and bibliography

Use [Base.lath](../../crates/lath/examples/paper/Base.lath) and
[Result.lath](../../crates/lath/examples/paper/Result.lath) in one directory.
The first manuscript defines `next`. The second imports it, refers to
`Base.next` and proves `n < Base.next n`. The [alternative second file](../../crates/lath/examples/paper/Claims.lath)
exercises assumptions, a conjecture and a hole. Use it in place of
`Result.lath` since both declare the same module.

For the first pair, save these exact UTF-8 bytes without a trailing newline
in the file named by the manifest below.

```json
[1,"sources",[["Order","A. Author, Order theory."]]]
```

```toml
schema = 1

[package]
name = "Study"
version = "1.0.0"

[paper]
bibliography = "sources.e86f3f0be74bcf5deb307ba28f3c60a706265fb8a6930f826324a4d89a7d5181.bib"
```

The [bibliography binding](paper.md#binding) is `bibliography sources`.
The built-in `lath.paper.index.v1` processor accepts the JSON array
`[1, name, entries]`. Each ordered entry consists of a unique `NAME` key
and nonblank text. Require at least one entry. A citation like `cite Order`
can precede the binding. Keys and logical names are case-sensitive.
The `.bib` suffix here denotes inert indexed data. Raw BibTeX commands
and styles are outside this format.

The last component of the configured path must be
`NAME.SHA256.bib`. The lower-case digest covers the entire file, including
whitespace. The project lock binds that path through the manifest and
settings. Replacing the contents under the old name fails. To revise a
resource, select the new digest in the manifest and explicitly refresh
the lock. The renderer also checks the digest against the captured input
and records `resourceSha256` separately from `sha256`, the hash of the
canonical [D01 index](paper.md#binding). A configured resource is checked
even when no citation uses it. A missing file or binding, a stale digest,
an invalid index or a duplicate key prevents output.

## Binding and formula ranges

Retain original source bytes and linked MIR during the existing
[module pass](modules.md). Read the bibliography through the same held
project handles. Check the captured environment and worker executable
before checking proofs. Recheck the files, environment and live session
before returning the result. A replacement with identical bytes still
invalidates the input if its file identity changed. Closure or cancellation
of a worker revokes earlier successes from that session. Rebuild a draft
only against the same snapshot. The top-level diagnostics distinguish
an absent worker (`paper.backend_unavailable`) from a revoked or
untrusted session (`paper.session_revoked`).

Render all modules of the root package in dependency order. Preserve
manuscript order within each module, including private declarations.
Follow the [paper rules](paper.md#structure) for metadata, sections and
subsections across that sequence. A local display uses its own label.
Cross-module references follow the exact visible declaration occurrence
in the linker. A qualified and short reference to the same target count
as duplicates. External packages can supply mathematical dependencies.
They contribute no pages, so references without a printed destination
fail. Display equations carry no proof status.

The result has `format` equal to `lath.paper`, `version` 1, `snapshot` and
`lockSha256` from the project receipt, a complete `tex` string, `state`,
`verified`, `diagnostics` and the following collections. All ranges are
half-open UTF-8 byte intervals.

| Field | Interpretation |
| --- | --- |
| `items` | Ordered paper and declaration rows. Use `unit`, `revision` and MIR `id` together. `source` covers the node's syntax origin. `generated` covers its TeX, including the proof of a declaration. |
| `references` | Printed references with the qualified `target` and a generated label such as `L2`. |
| `citations`, `bibliography` | Each citation records its key and zero-based entry index. The optional binding retains the resource and both digests. |
| `formulas` | Each rendered expression records its `unit`, `revision`, `id`, `type`, incoming `owner` and edge `role`. The `source` interval is the expression's MIR origin. The `generated` interval selects exactly its `tex` inside the article. |
| `claims` | Declaration records keyed by qualified identity. Includes dependency records for the linked packages. |

For example, the `conclusion` edge of `Study.Result.higher` points to a
typed strict comparison. Its generated range selects
`(n < \mathrm{Base.next}(n))`. The renderer follows ordered operands,
binder identities, selected types, annotations and casts. It checks the
operator signature against the closed catalog and parenthesizes binary
operations. A calculation can display the same endpoint in adjacent
steps. Distinguish occurrences by owner and role. Hypotheses, witnesses,
proof arguments and intermediate propositions use the same expression
renderer. Preserve branch and induction scopes in the proof text.

## Claim evidence

Use the state of the individual claim when reading an article. A checked
definition or theorem may occur next to an unproved conjecture.

| State | Reading |
| --- | --- |
| `verified` | The definition or proof passed full checked replay without additional axioms. |
| `conditional` | Replay succeeded under the listed authorized premises. The outer claim has `verified: false`. |
| `axiom` | A declared additional premise. Display its authorization separately. |
| `conjecture` | An explicitly unproved claim. It cannot be used as proof evidence. |
| `incomplete` | A hole, missing derivation or unfinished dependency remains. Inspect `holes` and diagnostics. |
| `rejected` | Invalid evidence or an unauthorized dependency. |
| `unavailable` | No current check, an unsupported projection or unavailable backend. |

The [claim checker](../../crates/lath/src/paper/claims.rs) reconstructs
each declaration and its dependency closure from the source ranges.
Require agreement between linked references and typed MIR edges. Give
every projected declaration, including the target, a fresh identifier.
The flattened program shares a namespace with imported Lean declarations.
For example, `Number.Base.hidden` must not be interpreted as Lean's
`hidden`. Use the same alias for each occurrence of a declaration in its
own check and in later checks. Substitute only the recorded declaration
name and resolved uses. Preserve the original formulas, arguments, binder
order, visibility, dependencies and qualified identities. The fresh names
are private to the checking units.
`projection.source` is the standalone checking unit. Each
`projection.origins` row relates its `projected` range to the original
path, revision, range and declaration identity. Diagnostics marked
`location: "projection"` use the checking unit's coordinates.

An approval selects a unique pair of original source SHA-256 and local
axiom name. An edit to that unit, even to prose, invalidates the approval.
Only a closed approved proposition can become an explicit hypothesis.
Keep its formula, origin and fresh name in the projection. A conditional
predecessor must itself be checked. Its use supplies the required
hypotheses explicitly. Reject proof credit when inferred steps silently
use a generated premise. Parameterized extra premises or conditional
predecessors requiring unsupported applications withhold the check.

A successful `proof` is the [completion report](completion.md) for that
projection, including both independent interpretations, both kernel
checks and the [dependency audit](audit.md). Its inner success can
establish a conditional result under the stated assumptions. A local
hypothesis or an axiom never receives a verified label. The article
summarizes printed declarations in descending priority of rejection,
unavailability, incompleteness, conditionality and verification. An
unapproved axiom counts as rejection, an approved one as conditional,
and a conjecture as incomplete. A document without declarations is
incomplete. Typesetting cannot change any of these decisions.

## TeX and public checks

The built-in article template uses T1, `cmap`, `lmodern`, `amsmath` and
`amssymb`. The renderer escapes text and references as data, including
backslashes, percent signs and both carets of a TeX escape. Labels and
citation identifiers are generated internally. Selected mathematical
Unicode symbols have fixed spellings. Other unsupported characters
appear as visible `[U+XXXX]` codes. Original item and bibliography text
remain available in JSON. The implementation limits formula and proof
nesting to 128, projection size to 4 MiB and article output to 32 MiB,
in addition to project and compiler limits. Long formulas may require
manual layout review.

The [development client](../../crates/lath/examples/paper_probe.rs)
accepts `{"root":"Study","approvals":[]}` on standard input. Build with
`cargo build --release --locked --offline --example paper_probe`.
Use `lock` only to create or refresh the root lock, then `render` for
live replay, `offline` for a draft or `cancel` for the revocation control.
Use the same executable throughout because the lock includes its digest.
These are qualification operations.

Run `python3 tools/qualify.py run D02` with the pinned Lean installation
and provisioned TeX distribution. The [public checks](../../tests/qualification_typesetting.py)
compare generated ranges to independently located expressions and written
TeX. They run pdfLaTeX twice in a fresh directory with shell escape
disabled and restricted file access. They inspect the log and extracted
PDF text, including cross-references, citations, inert command-like prose
and the distinct claim labels. The renderer itself never interprets a
manuscript or bibliography as a TeX program. Support for a release
platform still requires the [offline installation checks](../release/v1.0.0.md).
