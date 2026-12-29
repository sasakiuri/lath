# Lath v1 manuscript language

The normative target consists of the [grammar and syntax pairs](grammar.toml),
[closed catalog](catalog.md), [method contracts](../naming.md#method-catalog)
and the judgments below. They specify one source language across all tools.
See the [installed command](../release/contracts.md) and the [historical Python grammar](../spec.md). The public
[judgment pairs](judgments.toml) include deliberate semantic errors that
must survive parsing. They supply test inputs, never verification evidence.

Use [directed equality](directed-equality.md) to change one occurrence
under addition or multiplication using a named premise.

Two preview forms support proofs in provisioned projects. See
[library proofs](library-proofs.md) for ordinary mathematical steps and
[explicit arguments](explicit-arguments.md) for fully applied terms.

## First example

```text
theorem positiveImage
  let A, B : Set ℝ
  let f : ℝ → ℝ
  assume subset : A ⊆ B
  assume positive : ∀ t : ℝ, t ∈ B → 0 < f(t)
  show ∀ x : ℝ, x ∈ A → 0 < f(x)
proof
  take x
  assume member : x ∈ A
  have inside : x ∈ B by inclusion subset member
  have atPoint : x ∈ B → 0 < f(x) by specialization positive at x
  by implication atPoint inside
end
```

The proof introduces an arbitrary real and discharges a membership hypothesis.
The middle steps use the ordered premises `subset, member` and substitute
that real for `t`. Reversing the inclusion changes the theorem and removes the
evidence for `inside`. Replacing just `inside` by `member` in the last line
preserves the statement and fails implication elimination.

[Proofs using a project library](library-proofs.md) use the same parser
and a project-specific environment. The explicit namespace selects this
extension. Each imported name, binder and proof step needs checked evidence.

## Reading the grammar

In `grammar.toml`, start at `document`. Each named production must consume its
whole fragment in a pair test. Quoted words and symbols in a production
are literal tokens. Space separates grammar symbols, ` | ` separates ordered
alternatives, and suffixes `?`, `*`, `+` mean optional, zero or more, one or
more. Try alternatives at the same position until one succeeds. Repetition
is greedy. A successful local choice stands even if its caller later fails.
The second column of each pair is a syntax error even before typing.

* Use UTF-8 without normalization. Ranges are half-open byte offsets.
  Ignore horizontal spaces and tabs between tokens. A `--` comment outside
  a quoted string runs to end of line. Retain the original bytes of all
  trivia. Each nonblank, non-comment line ends in one `NL`, LF or CRLF,
  implicit at EOF. Indentation illustrates scope. The grammar determines it.
* Scan maximal ASCII identifiers `[A-Za-z][A-Za-z0-9_]*`, decimal numerals
  `[0-9]+` (`NUM`), and `<=` as whole tokens. `NAME` excludes `admit`,
  `auto`, `by`, `do`, `exact`, `fun`, `have`, `if`, `Lean`, `let`,
  `match`, `show` and `sorry`. Other words are contextual. `HOLE` is
  `?` immediately followed by an identifier. `TEXT` is double-quoted Unicode
  with escapes `\"` and `\\`. Exclude unescaped quotes, backslashes and
  U+0000–U+001F. Other terminal symbols are the listed single glyphs.
* `METHOD` matches one whole catalog phrase through the end of the reason,
  ignoring inter-token spacing. A method has priority over a reference.
  Write `by Lean symmetry` to select evidence named `symmetry`. Every
  explicit or legacy application is inert syntax until resolution and
  type checking. Reject tactics, commands and unresolved placeholders.
* In decreasing precedence use parentheses, absolute value and application, square,
  unary minus, multiplication and division, addition and subtraction, intersection,
  union, comparison, logical negation,
  conjunction, disjunction, implication, equivalence. Fold repeated binary
  operators left except for right-associative implication and composition.
  Always enclose composition in parentheses, as in `(g ∘ f)(x)`. Comparison,
  square and equivalence cannot chain at one level. A quantifier extends
  through the entire formula after the comma. It can begin the right side
  of implication or equivalence. Use parentheses in other operand positions.
* Canonical forms use `:` after a quantifier, `∈` for a scalar `let`,
  `:` for other signatures, `f x` or `f (x + y)` for application, and the preferred
  [compatibility spellings](../naming.md#compatibility-and-reserved-words).
  Accept `x ∈ ℝ` in a quantified binder, `f x`, `<=`, `×` and `·`. Print
  `≤` and `*`. Keep author names, ordered binders, premise choices,
  expression structure and comments. Never infer an omitted argument
  by changing the statement.

## Declarations and typing

The [real scalar extension](real-scalars.md) adds qualified claims,
implicit scalar parameters, four operations and explicit real proof rules.
The [integer extension](integers.md) adds ℤ, unary minus, subtraction
over ℕ and ℤ and an explicit cast from ℕ to ℤ. The [rational
extension](rationals.md) adds ℚ, fractions, explicit casts from ℤ into ℚ
and from ℚ into ℝ, scalar disequality and cancellation with evidence.
[Real cancellation](real-scalars.md#cancelling-a-real-denominator)
requires evidence for the denominator in the goal. Check the extension
versions and typing restrictions before consuming an extended graph.

Write Γ for the ordered scope and Γ ⊢ e : T for a uniquely resolved term.
A name denotes the identity introduced at its binding site. Reject a second
active binding of that spelling, including an imported or protected rule.
Sibling scopes may reuse a spelling. A binder may be used only in its body.
Capture-avoiding substitution replaces occurrences of the selected identity.
Freshen internal binders before descending if needed. Preserve the external
source names and report any collision on reification.

1. A module name identifies one file within its locked package. Use its
   project-relative file stem when omitted, with directory components as
   namespace segments. Imports identify locked modules. Reject cycles, path
   escapes and unresolved or ambiguous names. Resolve local declarations
   in order. Require an earlier accessible declaration or an imported
   public export for every external use. A private name never crosses a
   module boundary. A declaration defaults to public. With explicit
   `export` entries, expose exactly those local public declarations.
   Reject duplicate or unknown exports. Include private dependencies in
   the internal audit.
2. `let` introduces ordered, fixed parameters. Names in one binding share
   the given signature. A `Prop` parameter is a proposition, not evidence
   for it. Functions and predicates have a single argument in a supported scalar domain.
   Only scalar elements can be quantified. Γ, x : T ⊢ P : Prop yields
   Γ ⊢ ∀ x : T, P : Prop and Γ ⊢ ∃ x : T, P : Prop. A type binder
   contributes no set-membership assumption. Bound membership uses
   implication for a universal and conjunction for an existential.
3. Use exactly the [catalog signatures](catalog.md) for literals, operators,
   explicit annotation, application, composition and the natural embedding.
   Keep the selected structure, instances, universe levels, implicit inputs,
   argument order and casts. Require one solution. On ambiguity give
   alternatives and the annotation needed. An annotation constrains the
   existing type. It cannot convert a value.
4. Check a constant body at its declared domain. For `define f(x : T) : U = t`
   check Γ, x : T ⊢ t : U where U is a scalar domain or Prop. Omission
   of the result annotation means the parameter domain. For
   `define A : Set T = {x | P}` check Γ, x : T ⊢ P : Prop and form `setOf` of the resulting predicate. Bind the
   declared name only after the body checks. Record the original ordered
   definition and every unfolding used in a proof. A changed body fails
   a baseline comparison even at unchanged type.
5. Require Γ ⊢ P : Prop for each assumption and goal. In order,
   `assume h : P` extends Γ by h : P. The declaration abstracts over
   exactly its parameters and premises. A theorem and a lemma both need a
   proof of the displayed goal under Γ. An axiom declares an extra premise
   subject to policy. A conjecture records an unproved proposition.
   Neither has a proof block.

## Proof judgments

A proof begins with Γ ⊢ G. An action below replaces the pending goal or
introduces a local fact. A finish discharges it only when all listed
subproofs and side conditions succeed. The next branch label follows the
complete preceding subproof. Every branch starts in its parent's scope.
The matching `end` closes a theorem or local proof. No local name escapes
its enclosing subproof, no unfinished premise supplies evidence, and
every referenced proof must have the required type.

| Form | Requirement and result |
| --- | --- |
| `take x` | For ∀ x : T, P, introduce a fresh x : T with the written name and prove P. For A ⊆ B, take a fresh element of their common domain and prove x ∈ A → x ∈ B. |
| `choose y = t` or `choose t` | For ∃ y : T, P require Γ ⊢ t : T before introducing y. Prove P[t/y]. If written, y must match the binder. Later uses expand to t without an added equation. |
| `obtain x, h from e` | Require e : ∃ y : T, P. Prove the same outer goal with fresh x : T and h : P[x/y]. Neither can occur free in the exported conclusion or context. |
| `assume h : P` | To prove P → Q, introduce h : P and prove Q. For ¬P the new goal is ⊥. Discharge h on exit. |
| `contradiction h` | To prove G, temporarily assume h : ¬G and prove ⊥. Discharge h by classical contradiction and audit that principle. |
| `have h : P` | Prove P by the attached reason or nested proof before making h : P available to the rest of this block. Keep G unchanged. |
| `prove left`, `prove right` | For P ∨ Q prove the selected operand. |
| `first part`, `second part` | For P ∧ Q prove P and Q in that order, separately. |
| `forward`, `backward` | For P ↔ Q prove P → Q and Q → P separately. |
| `cases e` | For e : P ∨ Q, prove G under the left fact P and separately under the right fact Q. For e : a ≤ b use a < b and a = b, respectively. Record the exhaustiveness proof. |
| `induction n` | On a fresh arbitrary natural n from `take`, require the surviving context to be independent of n. Remove n. For goal P(n), prove P(0), then P(k + 1) with fresh k : ℕ and the named hypothesis P(k). |

Reduce x ∈ A ∩ B to x ∈ A ∧ x ∈ B and x ∈ A ∪ B to x ∈ A ∨ x ∈ B
when a rule needs the connective. Use only checked definition unfolding
and scoped definitional equality for these proof steps. Record every such
reduction and keep the original proposition for independent comparison.

| Reason following `by` | Required evidence in order | Conclusion |
| --- | --- | --- |
| `implication f h` | f : P → Q, h : P | Q |
| `inclusion s h` | s : A ⊆ B, h : x ∈ A | x ∈ B |
| `specialization u at t` | u : ∀ x : T, P and Γ ⊢ t : T | P[t/x] |
| `conjunction h k` | h : P, k : Q | P ∧ Q |
| `first conjunct h`, `second conjunct h` | h : P ∧ Q | P or Q respectively |
| `forward direction h`, `backward direction h` | h : P ↔ Q | P → Q or Q → P respectively |
| `contradiction h k` | h : ¬P, k : P | ⊥ |
| `falsity h` | h : ⊥ | G |

A named fact or exact application must have type G. Preserve argument
order and proof choice. A method constrains the last inference and every
required premise must be proved. `automatic reasoning` permits bounded
search. The default is 512 work units per step and depth 8 with a stable
candidate order. `clearly`, `obviously` and `therefore` request that search
for the displayed G. A `since` block must prove its premise and use it in
the inference for the middle line, which must match the final line and G
after substitution. A calculation proves each link in order. Require the
first left side, inherit only a missing later left side from the preceding
right side, and check all adjacent endpoints. A strict link yields strict
order. Otherwise a weak link yields weak order, and equalities alone yield
equality. Require the resulting relation and endpoints to match G.

## Evidence and transitions

Track proof state per declaration and exact revision. Apply these rules
to the whole transitive closure before granting any positive label.
Use unchecked → checking → terminal state for one frozen snapshot.
A rejection or an open obligation remains visible even when other
checks are unavailable. Record all causes.

| Event | State and consequence |
| --- | --- |
| New or changed source, resolution context, toolchain, policy or dependency | Invalidate affected evidence. Start again as unchecked. A trial cannot replace its baseline. |
| Declared conjecture or local hypothesis | Label as conjecture or hypothesis. A hypothesis is usable only within its scope. A conjecture cannot discharge an obligation. |
| Declared axiom | Label as axiom with exact identity and approval state. Only an explicitly authorized premise can support conditional results. |
| `?name`, `sorry`, `admit`, open dependency or incomplete search | Incomplete. Retain goal, context, name, search limits and failed attempts. Require unique hole names in one declaration. Never synthesize an axiom. |
| Scope or typing error, invalid proof, changed baseline, unauthorized axiom or failed comparison | Rejected with cause. A corrected submission starts a new check. |
| Missing evidence, unsupported conversion, unavailable worker, timeout, cancellation, unknown response or stale result | Unavailable. Withhold verification and retain distinct diagnostics. A later check must obtain complete current evidence. |
| Local success or generated candidate | Keep checking while awaiting verification. A local proof or a draft audit cannot change this to verified. |
| Complete closed proof or checked definition | Require kernel acceptance, independent typed correspondence to the frozen original and a complete per-declaration dependency audit. For conversion include both endpoints and the intermediate interpretation. Conditional if any approved extra premise is used, otherwise verified under the foundation policy. |

The foundation permits only `propext`, `Classical.choice` and `Quot.sound`.
Report actual use, including indirect use through definitions. A manuscript
with an explicit extra axiom can at most be conditional. A conjecture or
unfinished claim prevents a fully verified manuscript. Preserve independent
per-claim results. Only independently checked contrary evidence under the
same assumptions establishes a refutation.

## Paper nodes

Preserve item order. Permit a single title, any number of authors and a
single abstract before the first section. A subsection requires an enclosing
section. Prose and headings are inert data. Check a displayed equation
as a proposition in the visible scope and give it a unique label. Display
alone confers no proof state. References resolve to a unique accessible
result or display. A bibliography names a locked local resource and each
citation must identify a unique entry. Resolve paper links after collecting
the labels, separately from declaration order for proof use. Reject
duplicate and dangling links. Escape text as data and derive mathematical
rendering and claim labels from the same checked nodes as the compiler.
