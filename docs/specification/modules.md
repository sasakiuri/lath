# Project module graph v1

The read-only `lath-preview modules` probe accepts one JSON object on stdin.
It resolves exactly the listed manuscripts under a single [project](project.md).
For example, take an existing project with `lath.toml` at its root and these two
files.

`Data/Naturals.lath`

```text
private define zero : ℕ = 0
define successor(n : ℕ) = n + 1
define one : ℕ = successor zero
```

`Article.lath`

```text
module Paper.Results
import Data.Naturals
define two : ℕ = Data.Naturals.successor one
```

```sh
python3 - <<'PYTHON' | lath-preview modules
import json
import os

print(json.dumps({"root": os.getcwd(), "files": ["Article.lath", "Data/Naturals.lath"]}))
PYTHON
```

The direct dependencies of `Paper.Results.two` are `Data.Naturals.one` and
`Data.Naturals.successor`. Its closure also includes `Data.Naturals.zero`.
The graph is an internal audit record. Only the names listed in each
module's `exports` enter a consumer's import scope.

## File and namespace identity

* Supply a project root without dot segments. A relative root resolves
  against the caller’s working directory. Require a valid root manifest, strict
  UTF-8 manuscripts and unique relative paths ending in `.lath`. Each path
  segment including the stem must be a [grammar](grammar.toml) `NAME`.
  Treat path components differing only by ASCII case as colliding when
  they identify two spellings of a file in the request. Reject dot segments,
  repeated separators, drive prefixes, backslashes, nested projects, aliases
  through symlinks or hard links, and nonregular files. Require stable file
  identities and exact bytes on reread.
* The current filesystem implementation requires Linux x86-64 and
  `/proc/self/fd`. Other platforms fail closed. Supply 1 to 4096 files.
  A relative path may use at most 4096 bytes. Each manuscript and the
  manifest can use up to 4 MiB each. The manuscript total is at most 32 MiB.
* A `module` header sets the case-sensitive namespace. Without a header,
  drop the extension and replace each slash by a dot. A header can choose
  a different namespace. Require one file per namespace and one declaration
  per local name. Within this package a declaration ID joins the namespace
  and local name with a dot. The inventory never causes a directory scan,
  fetch, lock update or implicit import.
* Require each import to identify a unique listed module exactly once.
  Repeatedly process the lexicographically first module whose imports have
  already been processed. Reject any remaining cycle, including a self
  import or a cycle through an unused dependency.

## Visibility and types

Read the headers from the shared parser's complete document AST. In graph
order, lower each source with the [MIR](mir.md) resolver. Only direct imports
supply external bindings. In the internal linked view, `lath.mir.linked`,
the `external` map associates each `declaration:external:` ID with its
declared type. The suffix is the fully qualified declaration ID. Keep local
v2 graphs self-contained.

Use earlier declarations in the same file by local name. An imported name
can be written either fully qualified or, if exactly one direct import
exports it, by short name. No import order breaks a tie. Reject capture by
a declaration, binder or equation label, even if the imported short name
is ambiguous. A paper reference can also target a local document anchor.
A cross-file paper reference needs the same access rights as a mathematical
use. Conjectures may receive paper references but cannot supply mathematical
values or proof evidence.

Declarations default to public. Any explicit export list selects exactly
the listed local public declarations. Reject unknown, repeated, imported or
private entries. An omitted name is inaccessible to clients even when
qualified. Reject inaccessible local names in an exported statement,
including assumptions. Keep dependencies on private definitions and proof
helpers in the internal closure. A definition's public signature consists
of its declared type. Its body remains available for the audit.

The [v1 catalog](catalog.md) owns every operator signature. There is no
source declaration for a new instance or an override of an existing one.
Use the selected structures from the linked MIR, including operand types,
argument order and explicit casts. Reject ambiguous or inconsistent types.
The catalog fixes the intended operation. Exact elaborated instance terms,
proof obligations and transitive kernel evidence require separate checks.

## Result and failure contract

The version 1 graph returns `complete: true` for a successful link and
always returns `verified: false`. Imported theorem signatures supply no
proof premises in this phase. A proof step requiring an inferred witness
from a missing external premise fails if its binder type is unknown.
Unfinished proofs, unapproved axioms and invalid proof methods cannot be
certified by a graph. Consumers must check the manuscript and its proof
dependencies independently before using any result.

| Field | Contents |
| --- | --- |
| `manifestSha256`, `instanceOwner` | Lowercase SHA-256 of exact manifest bytes and `lath.catalog.v1` |
| `order`, `modules` | Names and corresponding records in the deterministic processing order |
| Module `name`, `path`, `revision` | Namespace, relative path and lowercase SHA-256 of exact source bytes |
| Module `imports`, `exports` | Direct module names in import order and qualified public IDs in declaration order |
| Module `declarations` | All declarations in source order, including hidden declarations |
| Module `references` | Each resolved declaration occurrence in source order, with exact written `name`, qualified `target` and half-open UTF-8 byte `span` |
| Declaration `id`, `name`, `form`, `visibility`, `exported` | Qualified identity, local name, declaration kind, source access and effective export flag |
| Declaration `type`, `signature` | MIR type or role marker, plus the declared definition type or the original claim statement |
| Declaration `structures`, `dependencies`, `closure` | Sorted unique operation signatures, direct declaration IDs and their complete transitive union |
| `fingerprint` | Lowercase SHA-256 of the whole graph with this field omitted, encoded as compact UTF-8 JSON with sorted object keys, Unicode characters unescaped and no newline |

Absolute checkout paths and caller file enumeration order do not affect
the fingerprint. A source revision, changed import, renamed file or manifest
edit changes it. The fingerprint describes this package snapshot only.
Locked package and toolchain identities belong to the project lock.

Failures return an `error` object and exit code 2. The message prefix
identifies the failure. For example, `module.cycle` and `module.missing`
identify graph errors. `module.ambiguous`, `module.unbound`, `module.private`,
`module.capture` and `module.signature_leak` identify lookup or visibility
errors. Type and binder errors retain their diagnostic identifiers. No
partial graph is published. Replay the public fixtures with
`python3 -m unittest -v tests.qualification_modules` after a release build.
