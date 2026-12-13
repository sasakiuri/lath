# Lath process protocols

Run `make backend` from the repository root with the pinned Lean 4.19.0 and Mathlib 4.19.0. The backend is a local compiler component. Only run it on trusted project inputs. Neither Lean elaboration nor the command filter supplies a security sandbox.

## Editor and agent session

The editor protocol remains at **version 1**. Its version is independent of the compiler-to-Lean protocol.

Start `python3 -m lath serve --timeout 90`. Send one UTF-8 JSON object per line. Standard output contains exactly one JSON line per input, in order. Use an integer `id` and `version: 1`. A success contains `result`. An error contains `error.code` and `error.message`, with optional source details. Both echo the ID when available. A successful query can describe a failed or incomplete proof.

```json
{"version":1,"id":1,"method":"capabilities","params":{}}
{"version":1,"id":2,"method":"search","params":{"source":"theorem swap\n  let x, y ∈ ℝ\n  show x + y = y + x\nproof\n  calculation\n    x + y = y + x  by ?reason\nend\n","declaration":"swap","step":"?reason"}}
{"version":1,"id":3,"method":"verify","params":{"source":"theorem swap\n  let x, y ∈ ℝ\n  show x + y = y + x\nproof\n  calculation\n    x + y = y + x  by commutativity of addition\nend\n","search":["swap"]}}
```

| Method | Required parameters | Additional parameters | Result |
| --- | --- | --- | --- |
| `capabilities` | None | None | Available methods and the worker handshake |
| `ir` | `source` | `lean`, `budget` | [Mathematical IR](mir.md) and local diagnostics |
| `inspect`, `search` | `source`, `declaration`, `step` | `budget` | Context, revision, obligations, and for search the local candidates |
| `try` | `source`, `revision`, `declaration`, `step`, `replacement` | `budget` | Candidate source, before and after verification, axiom delta |
| `verify` | `source` | `lean`, `budget`, `against`, `baselineLean`, `expand`, `search` | Local analysis, baseline comparison and Lean evidence |
| `roundtrip` | `source` | `lean`, `budget` | Both endpoints and independent preservation flags |

Source, baseline and replacement are strings. `lean` and `baselineLean` select the restricted Lean grammar with booleans. The defaults are Lath and the format of the candidate respectively. The search budget is an integer from 0 through 4096, default 512. A step is a string such as `s1`, `line:8` or `?hole`. An expansion names one declaration. The search option on verification names an array of declarations for additional Lean semantic queries. The local `search` method can operate on open proof obligations. Lean search runs on a successfully elaborated declaration.

Sessions do not accept file paths or write edits. For a durable change, run the revision-checked `python3 -m lath apply` command. It rechecks the file after taking the directory lock. A changed statement or definition blocks a successful repair even if the new declaration typechecks. Use `--backend worker` for verification, round trips, trials and edits with the structured adapter. The one-shot `reference` mode remains the CLI default during migration.

### Reading a suggested reason

The envelope's `method` selects an API operation. Inside a result, an optional `method` string names a mathematical inference.

Request 2 returns a **suggestion** in `result.candidates[0]`. Its `reference` is `add_comm x y`, its `method` is `commutativity of addition` and its `remaining` list is empty. The candidate still has `verified: false` and the source still contains a hole. A candidate can omit `method`, for example when it cites a local assumption. Check `remaining` for missing premises even when a suggestion has a name.

Request 3 supplies the **chosen method** in the proof. Read `result.declarations[0].steps[0].method` for that choice and `completion.term` on the same step for the reconstructed proof. The same step fields appear directly under `result` for `inspect` and `search`. A named method restricts the final inference. If it fails, the step retains its method and the obligation stays open. The [IR export](mir.md#proof-provenance) records the method and a compact search summary.

Check **`result.verified`** for the whole submitted document. The separate `result.lean.search.swap` query examines the elaborated theorem. Its candidates use Lean's `lemma`, `term` and `metaChecked` fields. Their status has no bearing on the validity of the submitted proof.

## Lean adapter

The compiler starts `lake env lean --run backends/lean/Main.lean`. The compiler-to-Lean protocol uses **version 2**. The version bump makes proof graphs, instance selections and auxiliary evidence mandatory even without display expansion. Upgrade both sides together. A v1 worker or client fails the handshake. The compiler never downgrades to a weaker response. Do not forward editor requests directly. The Python front end parses every supported declaration, resolves obligations, materializes reasons and parses the emitted proof again. It also appends independent Lean examples checking theorem types with explicit quantifiers and implications, and definition bodies with reflexivity. The adapter accepts the single pinned import and only declaration commands. Raw Lean is trusted compiler output.

Use one UTF-8 JSON object per LF-terminated frame. Both directions have a 32 MiB limit including LF. The request keys are exactly `version`, `id`, `method` and `params`. The adapter accepts strings, string arrays and unsigned decimal integers up to 64 digits in the parameter object. Duplicate keys fail after JSON escape decoding. Use direct UTF-8 for supplementary characters on input. The pinned Lean decoder does not preserve UTF-16 surrogate escapes. The adapter rejects these escapes and NUL. Responses must use the exact defined fields, valid Unicode strings and integer numbers. Unknown fields, non-finite values and unexpected verification flags invalidate the session. All IDs are positive integers and must increase within a worker process. The Python client starts in a fresh random 128-bit range and increments on each wire exchange. Match the reply's version and ID exactly and require exactly one of `result` and `error`. A parse failure can have a null ID and invalidates the client session.

```json
{"version":2,"id":1,"method":"capabilities","params":{}}
{"version":2,"id":2,"method":"verify","params":{"code":"import Mathlib.Data.Real.Basic\ntheorem fresh : True := True.intro\n","names":["fresh"]}}
```

* `capabilities` takes an empty object and returns `leanVersion`, `methods`, `features`, `imports`, `trustLevel` and `timingsNs.imports`. The client requires the pinned compiler, the real-number module, integer trust level zero and the features `collectAxioms`, `typeExpr`, `bodyExpr`, `instances`, `expand` and `search`.
* `verify` accepts `code` and a nonempty ordered array of unique declaration `names`. Optional `expand` and `search` arrays must select members of that list. Expansion targets must be unique. `budget` bounds the number of search candidates per distinct declaration. Repeated search targets are processed once, in first occurrence order. The backend's direct default is 32 and the maximum is 4096.
* Each request starts with a fresh command state from the imported environment, with automatic implicit declarations and asynchronous elaboration disabled. All declarations, including lifted helper proofs, must be accounted for. Lean can generate a nested proof such as `twiceReal._proof_1` for a numeral. The adapter records such a helper in `auxiliaries` only when it is a safe theorem used by the enclosing requested declaration. The matching `auxiliaryEvidence` entry contains the same fields as a primary declaration plus `owner`. The owner references the helper and its transitive axiom set includes every axiom the helper uses.
* `status` is `accepted`, `rejected` or `audit_failed`. `diagnostics` carry severity, message and one-based line and column in the **generated Lean input**. Local diagnostics retain the original Lath lines. A rejection says the supplied proof failed.
* Accepted results carry `declarations` in source order, both auxiliary arrays and top-level maps `axioms`, `unapproved`, `expansions` and `search`. Maps for optional operations are empty when unrequested. The axiom maps cover all requested declarations. The client recomputes the unapproved set from the per-declaration inventory. `timingsNs` separates parsing and elaboration including kernel checks, auditing and semantic search. A candidate's `metaChecked` means its type matched in the local telescope. Candidates always have `verified: false`. Only full verification can certify a replacement.

### Dependency closure

The optional verification parameter `"closure":1` requests a versioned
dependency graph. Omit the parameter for the original v2 reply. All other
values are invalid. An older adapter may reject the parameter. A client
requiring the graph must fail on that response. The base capabilities and
editor protocol are unchanged.

When requested, every full audit additionally returns `closure`, a strictly
name-sorted array of records with exactly `name`, `kind` and `dependencies`.
Each dependency array contains strictly sorted unique direct constant
names. Include the declarations and auxiliary proofs themselves and
exactly the constants reachable from them. Kinds are `def`, `theorem`,
`axiom`, `opaque`, `inductive`, `ctor`, `rec` and `quot`. Local edges include
the structure name of each projection in addition to explicit constants.
A rejection before a full audit has no graph. Neither a partial graph nor
a missing graph can establish a [complete audit](specification/audit.md).

### Elaborated expressions

Each declaration includes `name`, `kind` (`def` or `theorem`), `levelParams`, printable `type`, structured `typeExpr` and `bodyExpr`, direct constant `dependencies`, `instances`, pinned `imports` and transitive `axioms`. The body records the checked proof or definition value. Expansion only requests additional human-readable evidence.

A graph has a nonempty array `nodes` and a zero-based `root` pointing to its last node. All edges refer to earlier entries and every node must be reachable. The adapter shares closed subexpressions. De Bruijn indices are checked for scope across every path, including shared subterms. Free variables and metavariables are forbidden. Universe levels use `"zero"`, unary `succ`, binary `max` or `imax`, and declared `param` names. Presentation metadata is omitted.

| Node kind | Additional fields |
| --- | --- |
| `bvar` | `index` |
| `sort` | `level` |
| `const` | `name`, `levels` |
| `app` | `function`, `argument`, `binderInfo` |
| `lambda`, `forall` | `name`, `domain`, `body`, `binderInfo` |
| `let` | `name`, `type`, `value`, `body`, `nonDependent` |
| `nat`, `string` | `value` as text |
| `proj` | `name`, `index`, `structure` |

For applications, Lean determines the binder of the function at that point in the local context. The four `binderInfo` values use the `Lean.BinderInfo.` prefix with `default`, `implicit`, `strictImplicit` or `instImplicit`. The `instances` object maps each of `typeExpr` and `bodyExpr` to the ascending array of all `instImplicit` application indices. Follow each application's `argument` edge for the selected evidence. Both arrays are mandatory even if empty. The client cross-checks these indices and the sorted inventory of all constant nodes against the graphs.

Worker round trips also compare exact type graphs, universe parameters and definition body graphs. The `corePreserved` field is null when unavailable. Proof preservation compares the ordered materialized steps separately. This conservative check can reject two different encodings of mathematically equivalent claims.

### Failures, cancellation and lifetime

The server serializes requests. Each exchange has a wall deadline of 90 seconds by default, configurable with `--timeout` up to 3600 seconds. The Python client bounds Lean responses at 32 MiB. Its `cancel()` terminates the running worker and the POSIX process group. EOF closes an idle session. Interrupting the serving process cancels a pending exchange. No concurrent cancel message is processed on the same stream. On timeout, invalid frame, worker death or version mismatch, the client closes the session and reports an unavailable verifier. Restart the server to establish a new session. There is no implicit fallback or cached successful verdict.

The adapter additionally rejects repeated or decreasing IDs with `stale_request`. Envelope errors include `parse_error`, `invalid_request`, `unsupported_version`, `invalid_params` and `method_not_found`. Local errors include `syntax.unsupported` and `edit.conflict`. Transport and adapter errors include `timeout`, `cancelled`, `closed`, `disconnected`, `transport`, `invalid_frame`, `invalid_envelope`, `invalid_result`, `invalid_error`, `version_mismatch` and `backend_error`. Errors never constitute evidence that a proposition is false.

A worker binds its imported environment at startup. Rebuild and start a new session after changing Lean, Mathlib, the adapter or compiler settings. The only reuse is the imported environment. Edits still recheck the whole submitted document.

## Public protocol controls

After `make backend`, run `python3 -m unittest -v tests.test_backend tests.qualification_backend tests.lean_worker`. The public fault controls exercise the real adapter on malformed, duplicated and stale requests between clean declarations. Scripted child processes inject response faults after a valid handshake. These transport tests do not certify the meaning of a theorem. The checked adapter remains trusted for the truth of its kernel and dependency reports. Independent typed correspondence and a full dependency closure audit have separate release gates.
