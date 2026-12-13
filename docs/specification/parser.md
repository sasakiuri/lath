# Rust manuscript syntax v1

The [parser](../../crates/lath/src/parser.rs) embeds the [manuscript grammar](grammar.toml)
at build time. Every entry point uses the same ordered rules, greedy repetition,
[method phrases](catalog.md) and [lexical conventions](language.md#reading-the-grammar).
A source file cannot select a grammar or load an extension. The syntax preview
does not perform type checking, resolve names or establish a proof.

## Inspect a document

After provisioning the locked Rust dependencies, run these commands from the
repository root.

```sh
cargo build --release --locked --offline
target/release/lath-preview syntax < examples/strict_bound.lath
printf '%s' '[{"production":"formula","source":"∀ n : ℕ, n ≤ n"}]' |
    target/release/lath-preview syntax-batch
```

The Rust API is `parser::parse(source, production)`. Use `"document"` for a file.
The `syntax` probe reads UTF-8 and returns one JSON report. A document requiring
recovery gives exit 2 with the report intact. The test probe `syntax-batch`
takes an ordered array of source and production pairs, including fragments.
A valid batch returns an array of reports in input order even when individual
parses fail. Inspect each report. An unknown production or malformed request
is a command error.

| Field | Meaning |
| --- | --- |
| `version` | Integer 1, specific to the syntax report. The [MIR](mir.md) has a separate version. |
| `complete` | The requested production consumed the whole fragment without recovery. A named hole can be complete syntax. |
| `verified` | Always false. |
| `tokens` | Physical leaves in source order with kind, start, end and exact text. |
| `syntax` | Concrete syntax tree. Each record has a grammar or terminal kind, a span and ordered children. |
| `ast` | Abstract syntax tree with kind, optional value, ordered children and concrete origin. |
| `diagnostics` | Ordered errors with code `syntax.invalid` and the affected span. |

All spans are half-open UTF-8 byte offsets. Concatenate token text, including
blank lines, indentation, comments and line endings, to recover the source
byte for byte. Physical leaves are nonempty. The concrete tree includes
only significant tokens and the virtual final newline at EOF when needed.
That newline has a zero-width span and adds no bytes. The token preview also
recognizes quoted `text`, named `hole` leaves and the new mathematical symbols.
A colon and an equals sign are separate tokens. The existing strict token
probe still rejects hidden line breaks.

Both trees use depth-first postorder. A child is a zero-based index in the
same array and precedes its parent. The root is last. The origin of an
abstract record is an index into `syntax`. Indices are local to this parse.
An intermediate operator can originate at a concrete operator segment.
Use its operands to trace the entire expression.

Abstract nodes distinguish declarations, bindings, hypotheses, actions,
proof branches, calculations, reasons and paper content. Arithmetic and
logic nodes preserve operand order. Composition and implication group to
the right. Application, quantifier, annotation and cast nodes retain their
arguments. The abstract tree canonicalizes operator and branch aliases.
The concrete tree retains their spelling. For example, `by automatic`
applies a reference named `automatic`, while `by automatic reasoning`
requests proof search. Neither invokes search during parsing.

## Failure and recovery

The recognizer uses an explicit stack, memoizes successful and failed rule
matches for this request and removes abandoned alternatives before export.
For an invalid fragment it preserves all tokens, returns one invalid root
and reports the furthest attempted token or EOF. For an invalid document
it retains the initial module and imports or exports that parsed in order.
After leaving the header, try a complete top-level item at each remaining
line start. If none matches, preserve that line from its first significant
token through its newline as an invalid region and resume at the next
significant line. Missing required content at EOF gives an empty error
span. A later intact declaration remains inspectable. No recovery inserts
a premise, proof or delimiter. Require a complete document before lowering.

## Public controls

Run `python3 tools/qualify.py run R01` after the build above.
[The suite](../../tests/qualification_parser.py) compares the ordered
concrete trees and byte partitions against the Python specification,
including every positive production fixture, public manuscripts and
syntactically valid semantic mutations. Separate handwritten abstract
trees fix grouping, reason selection and cast direction. The negative
production fixtures and 10,000 distinct malformed documents must remain
rejected. The generator uses seed `0x4C415448`. For reproduction, hash the
ordered UTF-8 documents with each byte length prefixed as an unsigned
eight-byte big-endian integer. The suite fixes the expected SHA-256 and
reports the batch, index and source on disagreement.
