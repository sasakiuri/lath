# Linked manuscript view v1

The [paper rules](language.md#paper-nodes) use the [shared grammar](grammar.toml)
and [MIR v2](mir.md). The [executable specification](../../tools/spec_paper.py)
adds section containment and citation links to a complete document. It
does no proof search, Lean execution, typesetting or file access.

```text
title "An elementary bound"
author "A. Author"
abstract "A comparison on the natural numbers."
section "Order"
prose "The next display records the relation used below."
reference identity
equation identity : ∀ n : ℕ, n = n
subsection "Reflexivity"
theorem selfBound
  show ∀ n : ℕ, n = n
proof
  take n
  by reflexivity
end
reference selfBound
cite Order
bibliography sources
```

## Structure

Supply the exact source, package-qualified unit and any resolved bibliography
to `build`. The result has `format` equal to `lath.paper`, integer `version` 1,
`verified` false, the unmodified `mir`, ordered `items`, a nullable
`bibliography` binding and ordered `citations`. Each item has one existing
MIR `id`. Follow the MIR origin for its half-open source byte span. Use the
same graph to recover comments, proof structure, premises and obligations.

Flattening `items` in preorder must produce each paper and declaration
ID exactly once in source order. The module header, imports and exports
stay in the graph. Text is inert, even when it resembles proof syntax or
LaTeX. A title and an abstract may occur at most once each. Keep all
authors in order. All three forms must precede the first section.
Sections have ordered `children` until the next section. A subsection
requires a section and takes children until the next heading of equal or
higher rank. Section titles are text, never implicit reference targets.

## Binding

- Declarations and equations share one case-sensitive label space. Reject
  duplicate labels even if nobody cites them. Follow the MIR `target` edge
  for each reference. A forward paper link is legal. It has no effect on
  the scope of mathematical definitions, terms or proof steps.
- Follow the `formula` edge for a display. Require a resolved expression
  of type `Prop` in the lexical context at that point. Follow references
  transitively and reject unresolved definition bodies, even when a
  declared result type matches the display. A display introduces
  no proof or assumption. It may have the same printed formula as a
  theorem while retaining its own identity.
- A `bibliography` line selects the locked local resource by logical name.
  Its binding contains the MIR `id` and the trusted index `sha256`.
  Each `cite` resolves to a unique entry regardless of the line order.
  A citation record contains its MIR `id` and zero-based `entry` offset in
  that pinned index. References and citations have separate namespaces.
  Reject repeated links of the same kind to the same target.
- D01 accepts a pre-indexed resource from a trusted caller. Supply
  `Bibliography(name, entries, sha256)` with an ordered nonempty tuple of
  unique `(NAME, text)` pairs and an independent lowercase SHA-256 pin over
  the [canonical JSON](mir.md#envelope-and-identity) bytes of
  `[1, name, entries]`. Require nonblank text. The pin covers order and
  exact text. Index integrity alone establishes neither provenance nor
  typesetting safety. The [project layer](project.md) must bind that
  index to the actual resource bytes and approved processor. Never obtain
  a path, command or expected digest from manuscript text.

## Failures and replay

A `PaperError` identifies the unit, revision, offending span and diagnostic
code. Reject invalid syntax, misplaced metadata, orphan subsections,
duplicate or missing targets, unresolved display types and stale indexes.
The single-unit control rejects unavailable cross-module references.
Project visibility and locked multi-file resolution belong to P01, P02
and the D02 rendering path.

Pass the original source, unit and trusted bibliography to `validate` when
replaying a decoded tree. Require exact canonical bytes when decoding.
Any source edit changes the revision. Retaining a declaration ID across
a prose edit cannot authorize reuse of verification evidence. Carry
conjectures, axioms and unfinished reasons unchanged and withhold all
positive proof labels until [current evidence](language.md#evidence-and-transitions)
exists. Run `python3 tools/qualify.py run D01` for public controls.
