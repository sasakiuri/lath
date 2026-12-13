# Lath process protocols v1

Run `make backend` from the repository root with the pinned Lean 4.19.0 and Mathlib 4.19.0. The backend is a local compiler component. Only run it on trusted project inputs. Neither Lean elaboration nor the command filter supplies a security sandbox.

## Editor and agent session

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

The compiler starts `lake env lean --run backends/lean/Main.lean`. This lower-level interface uses the same envelope with a separate set of methods. Do not forward editor requests directly. The Python front end parses every supported declaration, resolves obligations, materializes reasons and parses the emitted proof again. It also appends independent Lean examples checking theorem types with explicit quantifiers and implications, and definition bodies with reflexivity. The adapter accepts the single pinned import and only declaration commands. Raw Lean is trusted compiler output.

* `capabilities` returns `leanVersion`, `methods`, `imports`, `trustLevel` and `timingsNs.imports`. The client requires the pinned compiler, the real-number module and trust level zero.
* `verify` accepts `code` and an ordered array of declaration `names`. Optional `expand` and `search` arrays must select members of that list. `budget` bounds the number of search candidates per distinct declaration. Repeated search targets are processed once, in first occurrence order. The backend's direct default is 32.
* Each request starts with a fresh command state from the imported environment, with automatic implicit declarations and asynchronous elaboration disabled. All declarations, including lifted helper proofs, must be accounted for. Lean can generate a nested proof such as `twiceReal._proof_1` for a numeral. The adapter records such a helper in `auxiliaries` only when it is a safe theorem used by the enclosing requested declaration. Transitive axiom collection still follows it.
* `status` is `accepted`, `rejected` or `audit_failed`. `diagnostics` carry severity, message and one-based line and column in the **generated Lean input**. Local diagnostics retain the original Lath lines. A rejection says the supplied proof failed.
* Accepted results carry `declarations` in source order, direct constant `dependencies`, `axioms` and `unapproved` by declaration, and optional expansions. `timingsNs` separates parsing and elaboration including kernel checks, auditing and semantic search. A candidate's `metaChecked` means its type matched in the local telescope. Candidates always have `verified: false`. Only full verification can certify a replacement.

### Elaborated expressions

Each declaration has a name, kind, universe parameters, a printable type and a structured `typeExpr`. Requested expansions include a `bodyExpr` and human-readable proof. The client requests bodies for definitions and theorems that use named methods or automatic completion. Expressions are directed acyclic graphs with a zero-based `root` index into `nodes`. Repeated subexpressions share nodes. Binders use de Bruijn indices. The node kinds cover bound, free and metavariables, universes, constants with level arguments, applications including implicit and instance arguments, lambdas, dependent function types, local definitions, natural and string literals, and projections. Presentation metadata is omitted. The graph is specific to the pinned Lean adapter.

The client checks response IDs and versions, declaration coverage, diagnostics, kinds, expression roots, node fields, universe levels, references to earlier nodes, expansions and the axiom policy. Worker round trips also compare exact type graphs, universe parameters and definition body graphs. The `corePreserved` field is null when unavailable. Proof preservation compares the ordered materialized steps separately. This conservative check can reject two different encodings of mathematically equivalent claims.

### Failures, cancellation and lifetime

The server serializes requests. Each exchange has a wall deadline of 90 seconds by default, configurable with `--timeout` up to 3600 seconds. The Python client bounds Lean responses at 32 MiB. Its `cancel()` terminates the running worker and the POSIX process group. EOF closes an idle session. Interrupting the serving process cancels a pending exchange. No concurrent cancel message is processed on the same stream. On timeout, invalid frame, worker death or version mismatch, the client closes the session and reports an unavailable verifier. Restart the server to establish a new session. There is no implicit fallback or cached successful verdict.

Envelope errors include `parse_error`, `invalid_request`, `unsupported_version`, `invalid_params` and `method_not_found`. Local errors include `syntax.unsupported` and `edit.conflict`. Transport and adapter errors include `timeout`, `cancelled`, `closed`, `disconnected`, `transport`, `invalid_frame`, `invalid_envelope`, `invalid_result`, `invalid_error`, `version_mismatch` and `backend_error`. Errors never constitute evidence that a proposition is false.

A worker binds its imported environment at startup. Rebuild and start a new session after changing Lean, Mathlib, the adapter or compiler settings. The only reuse is the imported environment. Edits still recheck the whole submitted document.
