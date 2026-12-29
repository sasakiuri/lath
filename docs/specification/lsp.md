# Editing Lath over stdio

## Connect an editor

On a provisioned Linux x86-64 checkout with the pinned Lean imports, build
the same Rust binary used by the [proof service](service.md).

```sh
cargo build --locked --offline --release --bin lath-preview
```

Configure a Language Server Protocol 3.17 client to launch
`/absolute/path/to/target/release/lath-preview lsp` with stdin and stdout
connected to the client. Associate `*.lath` with the language ID `lath`.
Use UTF-8 for files and UTF-16 for LSP positions. No daemon, separate
editor extension or network connection is required. For example, a
Neovim client with the built-in LSP API can use this Lua configuration
after setting the absolute executable path.

```lua
vim.filetype.add({ extension = { lath = "lath" } })
vim.api.nvim_create_autocmd("FileType", {
  pattern = "lath",
  callback = function()
    vim.lsp.start({
      name = "lath",
      cmd = { "/absolute/path/to/target/release/lath-preview", "lsp" },
      root_dir = vim.fn.getcwd(),
    })
  end,
})
```

Open a standalone manuscript. With the cursor on a proof step,
`:lua vim.lsp.buf.hover()` displays its scoped goal. Invoke
`:lua vim.lsp.buf.format()` to let the client request and apply a
checked formatting edit to the buffer. The server never writes a file.
Clients with push diagnostics, hover, full semantic tokens and document
formatting can use these operations independently. Qualification exercises
the wire protocol against a real process. It does not certify a particular
editor build or plugin.

In a standalone [library proof](library-proofs.md#quantify-over-a-set),
hover inside a bounded quantifier to expand its membership condition.
For example, in [SetMaps.lath](../milestones/SetMaps.lath), hovering on
`∃ x ∈ S, f(x) = y` displays `∃ x, (x ∈ S) ∧ (f(x) = y)`. The response
selects the innermost enclosing bound in the current snapshot and includes
the binder and both syntax identities in `data.bounded`. This source
view always reports `verified: false`. The external project still checks
the definition, the witness and the proof.

Hover on either direction of a direct [membership proof](library-proofs.md#prove-equality-by-membership)
to inspect its premise and goal. In [Intersections.lath](../milestones/Intersections.lath)
the two views share the element and reverse the left and right sides.
Each response identifies the selected branch and its own premise binder.
The branch range covers the direction label and its deduction.

For [explicit casts](rationals.md#embedding-into-the-reals) in a step
goal, hover shows each operand with its domain and target, such as
`Cast 2 / 4 (ℚ → ℝ)`. The optional `data.casts` array matches `casts` in
step inspection. Each entry includes `written`, the typed `operand`,
`from`, `to` and a `path` of array indices into the original typed goal.
An outer cast precedes its nested casts. Repeated occurrences retain
distinct paths.

For [polynomial identities](derivations.md#polynomial-identities), a
successful local derivation displays the equality chain on hover. The
optional `data.calculation` matches step inspection, with links back to
the proof. An exhausted attempt has no chain. A displayed derivation
still needs a kernel check.

Hover over a [calculation](library-proofs.md#calculate-with-named-laws)
to see the selected equality with both sides written out. The view
includes the reason and each law with its structure and carrier.
`data.link` and `data.number` identify the step. `data.laws` holds
the source law applications, possibly empty for a premise. As with
membership, the view is scoped to this snapshot and is unverified.

### Standalone buffer identity and scope

With the default launch command each URI identifies one open, standalone, in-memory Lath document.
Its logical unit is the UTF-8 percent-decoded final URI component without
a query or fragment. For example, `file:///tmp/%4Dain.lath` has unit
`Main.lath`. The full URI identifies the buffer even if several open
documents have the same basename. A client cannot select a filesystem
path, project root, policy or backend with an initialization option or
message. The server never opens a URI as a file. A workspace root from
the editor does not bind a project.

The snapshot uses the standalone v2 receipt, including compiler, adapter,
settings, policy, imports and exact UTF-8 source revision. The default
budget is 512 units per step. To compare another service call, use the
same logical unit, bytes, build and effective defaults. The result covers
only that in-memory manuscript. Imported projects and unsaved changes to
other files cannot supply evidence. Use the [project-bound v2
service](service.md#sources-and-methods) for a checked disk snapshot.
Any workspace UI should distinguish the standalone check from a project
verdict.

### Navigate a locked project

Launch a separate server with an explicit directory to follow declarations
across the [four-file example](project-conversion.md) or another linked
manuscript. Use the same provisioned compiler that created the lock.

```sh
target/release/lath-preview lsp --root /absolute/path/to/Study
```

Startup checks the manifest, dependency locks, installed imports and module
graph. A missing or stale lock fails with exit 2. The server never refreshes
a lock. Use an absolute `file://` URI for each linked source. Leave slashes,
ASCII letters, digits and `-_.~` intact and percent-encode other UTF-8 bytes
with uppercase hex. Only these precomputed URIs are recognized. Client
initialization options and workspace folders cannot extend the set.

Open `Conclusion.lath` and place the cursor on `Draft.selected` in the proof
of `conclusion`. Request `textDocument/definition` to get the name range of
`selected` in `Notes/Tools.lath`, even when that file is closed. Open the
latter file and repeat on `fixed` to reach `vendor/Number/Seed.lath`.

* Definition returns one `Location` or null. On a declaration name it
  returns that name's own location.
* `textDocument/references` requires a Boolean `context.includeDeclaration`.
  Results are ordered by URI and source position. Each range covers the
  whole written name, including its qualifier. The two occurrences of
  `value` in the definition of `both` have different targets. Explicit paper
  references count as uses. Comments, strings, binders and export directives
  contribute no uses. An unmatched position returns an empty array.
* Hover on a declaration or use shows its fully qualified name, form and
  written signature or type. The returned range covers the selected
  occurrence. The `data` object includes `identity`, `visibility`, `exported`
  and the requesting document's status. Other positions return null.
  Private and unexported declarations can be selected within their own
  module. Cross-module navigation follows only exported declarations.

The status reports `mode: "project"`, the root-relative unit and the
snapshot of all active sources. The server rechecks the disk capture and
environment before replying. A disk change retires this capture. Restart
the server after saving. Project mode also offers semantic tokens.
Formatting and quick fixes remain standalone operations.

### Unsaved project sources

An open, changed buffer replaces the captured bytes of its linked file in
memory. This includes files in a local dependency. A package present at
multiple paths in a diamond cannot be edited through a single representative.
Each overlay snapshot includes the base snapshot, original lock digest and
active source revisions. No lock, source or artifact is written. Undoing
the last difference or closing all changed buffers restores the original
input identity.

A changed snapshot retires pending work in every open buffer. Each receives
fresh diagnostics, even when its own version stays fixed. If the current
sources cannot be linked, navigation fails with `-32803` until repaired.
A malformed incremental edit suspends all project requests with `-32801`
until the buffer is resynchronized or closed. A proof hole keeps linked
navigation available and appears in the owning file's diagnostics.
Navigation alone never verifies a proof.

### Preview proof impact

When the server advertises `experimental.lathProofImpact`, request
`lath/proofImpact` with the `textDocument` of an open project buffer.
Optional `textDocument.version`, `revision` and `snapshot` constrain the
request to an observed state. For example, after opening the conclusion
in the four-file example the client can send

```json
{"jsonrpc":"2.0","id":42,"method":"lath/proofImpact","params":{"textDocument":{"uri":"file:///work/Study/Conclusion.lath","version":1}}}
```

The response identifies the requesting buffer and the complete project
snapshot. It also includes the disk `baseSnapshot`, `lockSha256` and the
sorted relative paths of unsaved `overlays`. The server runs a full
`verify` assessment with the held resources and active sources. It
rechecks all declarations, including those outside the affected paths.
Only a successful assessment of the complete project sets the top-level
`verified` flag. An unlinked project or unavailable proof service returns
a request error. Cancellation and edits retire pending results.

`claims` maps each visible declaration identity to its current name
location, source revision, proof state, verification flag, diagnostic
codes, statement comparison and checked core digest when available.
`removed` lists visible disk identities absent from the current graph.
A claim is `changed` if its own source, file, imports, declaration
metadata or direct reference targets differ. An `affected` claim has at
least one entry in `paths`. Each path starts at a changed declaration
and follows current dependencies to this claim. For each origin, the
server returns a shortest path with source order breaking ties. Private
or unexported declarations outside the requesting module are omitted
from `claims` and appear as null steps in paths.

For example, replace `by inner` with `by ?reason` in the proof of
`fixed` without saving. On the next request the state of
`Study.Conclusion.conclusion` is `incomplete`, with the path
`["Number.Base.fixed","Study.Draft.selected","Study.Conclusion.conclusion"]`.
`Scale.Base.increasing` remains verified. Closing the changed file
restores the disk source. Request a fresh check to obtain its verdict.

### Preview an open manuscript

Launch `lath-preview dev --root /work/Study` on a locked local project.
It speaks the same framed stdio protocol, inherits project navigation
and advertises `experimental.lathPreview = 1`. This is an authoring
session. The entire root manuscript, including its private source
excerpts, is visible to the client. Plain `lsp` sessions never serve it.

Open a project buffer. On every change clear the previous paper and
dependency view, including when the changed URI is an import. Read the
latest document identity from its diagnostics and send a new request.
For example, in a client that assigns request IDs, use the fields of one
`textDocument/publishDiagnostics` notification as follows.

```js
const {uri, version, revision, snapshot} = notification.params
const result = await request("lath/preview", {
  textDocument: {uri, version}, revision, snapshot
})
```

All four identity fields are mandatory. No client-supplied source,
approval, verdict, filesystem destination or alternate root is accepted
by this method. Use ordinary buffer synchronization for edits. For each
accepted request `$/lath/previewStatus` announces `unchecked` and
`checking` with the request ID in `request` and the same document identity.
Failure clears the view with `unavailable` and a request error. Treat
every error, cancellation, disconnect and stale identity as invalidation.
Ignore any reply whose request ID, URI, version, revision or snapshot is
no longer current, even after undoing an edit. Keep the view empty until
a fresh response arrives.

A successful response contains the document identity, disk
`baseSnapshot`, `lockSha256`, current `overlays` and an `article`.
Use the [offline HTML](typesetting.md#offline-reading-view) from
`article.html` in a script-free viewer. Its source, TeX and MathML
intervals refer to the ordered items and formulas for this snapshot.
The `lath.preview` v1 article carries a `graph` keyed by qualified names.

* Follow `uses` to each direct dependency. Follow `usedBy` back to the
  claims that depend on it. The links in the HTML point to the same
  `label` fragments. A citation or a prose reference alone adds no proof
  edge.
* Each local node records its declaration, source interval, revision,
  proof state, statement comparison, core digest when available,
  assumptions and open goals. `holes[].display` renders the typed goal.
  An unapproved assumption remains visible and blocks dependent proofs.
* An imported public declaration can be a boundary node. It has
  `external: true`, `uses: null` and links back into the manuscript.
  This gives no access to its proof or private dependency graph.
  A private imported assumption keeps a null entry in `axioms`.
  An explicit paper reference still needs a page in the root article.

The outer `verified` flag is always false. The article's state describes
the displayed claims. Each preview consumes a fresh assessment of the
whole linked project, with the original lock and unsaved buffers.
Only a full project verification can certify the project. A missing
lemma, missing page or dead worker returns `-32803` without an article.
A cancelled request returns `-32800` and an obsolete one returns
`-32801`. The next request can start a fresh worker. No preview writes
to disk or opens a network listener.

## Session protocol

Send JSON-RPC 2.0 objects with a `Content-Length` header counting **bytes**
of the UTF-8 JSON body. End each header line with CRLF, then send an empty
CRLF line and the exact body. There is no trailing delimiter. If present,
the content type must use UTF-8. Headers occupy at most 8192 bytes and each
body at most 32 MiB. Malformed JSON or a duplicate key returns a parse
error. Truncated bodies and ambiguous or oversized headers terminate the
stream. A request ID is a string or signed 32-bit integer unique among
pending requests.

1. Request `initialize` with client capabilities and send `initialized`
   after the reply. The server advertises `positionEncoding: "utf-16"`,
   open and close notifications, incremental synchronization (kind 2),
   hover and full semantic tokens. Standalone mode adds formatting and
   quick fixes with lazy resolution. Project mode adds definitions and
   references.
2. Notify `textDocument/didOpen` with URI, language ID, integer version
   and full text. Subsequent `textDocument/didChange` versions must
   increase strictly. Changes within one notification apply in order to
   the result of the preceding change. Each change contains either full
   text or a range and replacement text. If present, `rangeLength`
   must equal the removed UTF-16 length.
3. Notify `textDocument/didClose` to retire that generation and clear its
   diagnostics. To terminate, request `shutdown`, wait for a null result
   and notify `exit`. A clean shutdown exits 0. An early exit or EOF
   exits 1, invalid invocation exits 2 and a fatal transport failure exits 3.

Lines and characters start at zero. Ranges are half-open. CRLF is a single
line break, with both code units counted in an edit crossing it. A
supplementary code point like 🧮 occupies two UTF-16 code units and four
UTF-8 bytes. Reject positions inside surrogate pairs and outside a line.
A stale change is logged and ignored. A malformed edit for a newer version
invalidates the entire previous document. It produces an unavailable
status, null identity with a reason, empty diagnostics and a
`window/logMessage` error. Send a newer full replacement or close and
reopen before requesting more views. No prefix of a failed edit survives.

The server accepts up to 128 open documents, 4 MiB per buffer, 4096 edits
in a single update and 256 queued jobs before refusing further view
requests. Send a full update to batch larger change sets.

## Standalone results

The following example bodies omit the headers. After initialization, open
a manuscript with an incomplete proof and hover over the hole.

```json
{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/Main.lath","languageId":"lath","version":1,"text":"lemma keep\nlet x : ℕ\nshow x = x\nproof\nby ?reason\nend\n"}}}
{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///tmp/Main.lath"},"position":{"line":4,"character":4}}}
```

The diagnostic `proof.hole` covers characters 3 through 9 on line 4,
with exclusive end 10. The hover shows `keep s1`, `Variable: x : ℕ`
and `Goal: x = x`. The local view is unverified. A replacement must pass
a new check before any proof verdict can change.

| Message | Result |
| --- | --- |
| `$/lath/status` | Each accepted revision starts `unchecked`, then `checking`. A current terminal status includes declaration states, source dependencies and open obligations. |
| `textDocument/publishDiagnostics` | Ordered v2 findings with UTF-16 ranges and LSP severity. Each diagnostic retains the service byte span, code and related data in `data`, plus revision, snapshot and version. Suggestions include UTF-16 edit ranges when available. An unlocated diagnostic uses the start of the buffer and retains a null byte span. |
| `textDocument/hover` | Plaintext step, variables, premises, witnesses and scoped goal. The optional `data` extension preserves the step ID, typed goal, premises and document identity. Outside a unique step the result is null. |
| `textDocument/semanticTokens/full` | Relative five-integer token groups from the shared parser. The advertised legend orders keyword, variable, number, operator, comment, string, type, function and parameter. Holes use parameter. No modifiers are emitted. The result ID joins version and snapshot with a colon. |
| `textDocument/codeAction` | Ask for quick fixes at a cursor or over a range. Each entry previews a change to one named hole. |
| `codeAction/resolve` | Submit the chosen entry unchanged for replay. Only a successful check returns a versioned edit. |
| `textDocument/formatting` | Supply positive `options.tabSize` and boolean `options.insertSpaces`. The canonical Lath layout governs output. A checked change returns one whole-document edit. An unchanged document returns an empty list. A failed format returns error `-32803` without edits. |

Status and diagnostic notifications carry URI, document version, unit,
mode, revision, snapshot, state and a verification flag when the input
identity is available. A terminal state is `verified`, `conditional`,
`incomplete`, `rejected` or `unavailable`. Only a successful verification
with its independent comparison and complete kernel audit can report
`verified`. Conditional results remain unverified. Conjectures retain
their declaration form and local premises remain visible in the proof
context. An empty diagnostic list, hover, proposed edit or syntax tree
supplies no evidence of its own. Closing publishes an empty list with
state `closed`.

## Choose a reason

Use a client that supports literal actions, `codeAction/resolve` for
`edit` and versioned `documentChanges`. Open the
[two-premise example](actions.md) and place the cursor on `?reason`.
Request `textDocument/codeAction` with the open `textDocument`, a
UTF-16 `range` and `context.diagnostics`. In Neovim use
`:lua vim.lsp.buf.code_action()`. Review the title **Replace ?reason
with k** before selecting the action.

* A cursor on the hole or immediately after it selects that occurrence.
  A nonempty selection must overlap its token. The optional
  `context.only` filter must admit `quickfix`. The menu searches up to
  eight holes and returns up to 32 directly expressible, complete
  candidates in document and search order. Each action is limited to
  64 KiB. The menu neither runs a trial nor edits the buffer.
* Pass the entire action back as the parameters of `codeAction/resolve`.
  Its `data` identifies the versioned URI, open generation, revision,
  snapshot, declaration, step, range and [candidate ID](actions.md).
  The service reconstructs the choice from the open document and checks
  its evidence. A different title, payload or range cannot supply a
  replacement. A failed replay returns `-32803` with no edit.
* On success `edit.documentChanges` contains one `TextDocumentEdit`
  for the requested URI and version. It replaces just `?reason` with
  `k`. The client controls application and must check the version.
  Send `didChange` with a newer version to check the edited manuscript.
  The server issues no command, file write or `workspace/applyEdit`.

If other holes remain, the selected step needs its own kernel audit
in the same local context. A draft cannot rely on unchecked local
facts or branch witnesses. Remaining holes stay visible in the next
diagnostics, and the document remains incomplete.

## Cancellation and stale results

A coordinator owns the open documents and the only output stream. It
processes changes and cancellation while a separate serial worker runs
the common service. Each accepted update invalidates prior work for the
same URI. Results are bound to one buffer generation, version, revision
and complete input snapshot. Closing and reopening with identical
bytes and version still creates a new generation. A revoked Lean session
cannot supply evidence to the next operation.

An edit with a missing or invalid version cannot be ordered. The server
retires pending work and clears diagnostics for the last known version.
Until a newer full document arrives, the buffer is unavailable. An edit
with a valid but stale version is ignored.

Send `$/cancelRequest` with the original ID. A pending cancelled request
receives error `-32800`. A pending request superseded by change or close
receives `-32801`. The server drops obsolete diagnostic results.
Cancellation after a response has been sent cannot retract it. Clients
must also check that the displayed version still matches before showing
a result or applying a proposed edit. A client may pin a request with
`textDocument.version`, `params.revision` or `params.snapshot`. A stale
precondition fails with `-32801`. Invalid positions or missing documents
return `-32602`.
