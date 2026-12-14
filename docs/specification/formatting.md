# Formatting Lath manuscripts

Use the [shared service](service.md) on one UTF-8 manuscript. Formatting
is a read-only preview, including for a file in a [locked project](project.md).
It never replaces a source or refreshes a lock. With the provisioned Rust
preview, try these commands from the repository root.

```sh
target/release/lath-preview format examples/strict_bound.lath
target/release/lath-preview format examples/semantic/larger.lath --check --json
```

The first prints the formatted manuscript with its original line endings.
The second reports `format.difference` and exits 1 because the example uses
`∈` in two quantifiers. Check mode exits 0 only for byte equality after
the same checks. In [v2](service.schema.json) submit method `format` with
the original `source` and `unit`. The optional boolean `check` selects
check mode. For example, this request leaves the proof open.

```json
{"version":2,"id":1,"method":"format","params":{"unit":"Main.lath","source":"lemma pending\nshow ∀x∈ℕ,x=x\nproof\nby ?reason\nend","check":false}}
```

The result includes `text`, `changed`, the input `revision`, the
`formattedRevision` and the comparison `evidence`. Both revisions hash
exact bytes. Formatting itself always has `verified: false`. Review the
proposal against the same revision. A wording change remains subject to
the [edit policy](toolchain.md#formatting-and-edits).

## Canonical layout

Use two spaces per block depth. Indent statements and proof bodies once,
subproofs once more and a calculation's links beneath its header. Within
a `since` block, indent the middle line. Align each branch label with
its enclosing split. Keep each physical line and each explicitly written
left endpoint. Align comparison signs with the widest formatted left
endpoint in that chain, counting Unicode scalar values. Use two spaces
before a calculation's `by` and before an inline comment.

```text
theorem strict_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  calculation
    a ≤ b  by hab
      < c  by hbc
end
```

A continuation with no left endpoint inherits the preceding right
endpoint. The first line must give both. Never fill, suppress or change
a step to repair an inconsistent chain.

Separate binary operators and signature marks with spaces. Put a space
after a comma. Keep qualified names compact, as in `Base.next`, attach
unary `¬` and `↑` to their operands, and print `define f(x : ℝ) = x + 1`.
For term or predicate application remove one group only when the argument
is a single reference or numeral, as in `f(x)` becoming `f x`. Print
`f (x + y)` for a compound argument. Keep explicit precedence, nested
groups, casts and annotations.

Use the [language spellings](language.md#reading-the-grammar) for
`∀ x : ℝ, P x`, `∃ x : ℕ, Q x` and scalar `let x ∈ ℝ`. Use `≤` for
`<=` and `*` for `×` and `·`. In the corresponding grammar positions
expand `calc`, `case lt`, `case eq`, `case succ` and `by auto` to their
[preferred forms](../naming.md#compatibility-and-reserved-words).
Preserve the tokens of other proof reasons, including argument grouping,
explicit Lean applications, legacy references and holes. Never select a
different witness or infer a replacement method. A visible premise named
`symmetry` makes `by symmetry` unsafe to format. Write `by Lean symmetry`
to identify that premise explicitly.

Preserve every quoted string, escape, comment, line boundary and final
newline choice byte for byte. Keep comment-only lines with their original
indentation. Normalize horizontal whitespace outside strings and comments,
including emptying whitespace-only lines. Never normalize Unicode.

## Conditions for returning a proposal

1. Parse the original with the [manuscript grammar](grammar.toml).
   Refuse recovery trees and unsupported syntax such as matrix indexing
   or tensor products with `format.syntax`. Bound the original and proposed
   text separately to 4 MiB, including any alignment padding.
2. Assign layout and any permitted spellings at original concrete syntax
   positions. Parse the proposal with the same grammar. Compare tokens in
   order, including each comment, LF and CRLF. Require the same ordered
   abstract tree after removing source offsets. A second rendering must
   produce exactly the same bytes.
3. Resolve both versions against the same inputs. Match identities, types,
   dependency edges, obligations and diagnostics, allowing source positions
   to move. Refuse ambiguous method references. For a project, relink in
   memory and compare the module and paper references.
4. Replay completed proofs at both endpoints. Require matching typed
   declarations, proof terms, dependencies and axiom audits. Preserve
   unverified states. A hole must still name the same open obligation.
   It cannot hide an unrelated error in that declaration or another file.
   For [linked claims](typesetting.md), use the original qualified
   identities and compare both checking units under the same fresh names.
   Discard the proposal on a comparison failure or missing evidence.

The [layout tests](../../crates/lath/src/formatter/tests.rs) cover the
public examples, including CRLF variants, and reject changes to a
comparison, binder order, proof choice, grouping, prose or comment
attachment. The service performs the mathematical checks separately.
