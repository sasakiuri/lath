# Lath

A declarative mathematical language designed to express formal proofs as naturally as mathematicians write them, with bidirectional interoperability with Lean.

Lath checks proof steps locally, translates the manuscript into Lean, and asks Lean to check each declaration against its stated type. Humans and tools edit the same UTF-8 files. Rechecking a proof requires no model access.

## Writing a proof

For every real number, choose a larger one. The positivity of one explains why the witness works.

```text
theorem larger
  show ∀ x ∈ ℝ, ∃ y ∈ ℝ, x < y
proof
  take x
  choose y = x + 1
  since 0 < 1
    x < x + 1
  therefore x < y
end
```

The shorter [version](examples/semantic/clearly.lath) ends with `clearly x < y` after choosing the witness. Both versions require a proof. Search checks the types, matches expressions and premises, and builds a Lean proof term. A missing premise or an exhausted budget leaves an open goal.

```sh
python3 -m lath search examples/semantic/larger.lath larger s1
python3 -m lath to-lean examples/semantic/larger.lath
python3 -m lath verify examples/semantic/larger.lath --against examples/larger.lean
python3 -m lath roundtrip examples/semantic/reasoning.lath
```

See [how completion works](docs/completion.md) for the proof trace, library coverage and cost. Try the [algebra and order examples](examples/semantic/reasoning.lath) or the [natural embedding](examples/semantic/maps.lath).

## Examples

| Goal | Lath | Lean |
| --- | --- | --- |
| Combine a weak and a strict inequality | [strict_bound](examples/strict_bound.lath) | [source](examples/strict_bound.lean) |
| Choose a witness that depends on a quantified variable | [larger](examples/larger.lath) | [source](examples/larger.lean) |
| Define a real function and unfold it inside a chain | [successor](examples/successor.lath) | [source](examples/successor.lean) |
| Split a weak bound into strict and equal cases | [split_bound](examples/split_bound.lath) | [source](examples/split_bound.lean) |
| Prove a successor bound by natural induction | [step_bound](examples/step_bound.lath) | [source](examples/step_bound.lean) |

```text
theorem strict_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  calc
    a ≤ b  by hab
      < c  by hbc
end
```

## Run the examples

Run these commands from the repository root on Linux. Conversion, inspection, and unit tests only need Python 3.11 or later and its standard library.

```sh
python3 -m lath to-lean examples/strict_bound.lath
python3 -m lath from-lean examples/larger.lean
python3 -m lath inspect examples/strict_bound.lath strict_bound s1
python3 -m lath search examples/larger.lath larger s1
python3 -m unittest -v
```

Verification also needs Lean 4.19.0 and its bundled Lake. The repository pins Lean in `lean-toolchain` and Mathlib in `lake-manifest.json`. The first build requires GitHub access. If you have access to the Mathlib cache, run `lake exe cache get Mathlib.Data.Real.Basic` before building to save time.

```sh
lake build Mathlib.Data.Real.Basic
python3 -m lath verify examples/strict_bound.lath
python3 -m lath roundtrip examples/strict_bound.lath
python3 -m lath roundtrip examples/larger.lean
python3 -m lath verify examples/strict_bound.lath --against examples/strict_bound.lean --expand strict_bound
python3 -m unittest -v tests.lean_integration tests.lean_reasons
```

Run `make check` for unit tests, the Mathlib build, Lean integration tests, the [paired proof pilot](docs/evaluation.md) and the [completion benchmark](docs/completion.md#evaluation). Individual targets are `make test`, `make lean`, `make pilot` and `make completion`.

`verify` and `roundtrip` read files ending in `.lean` as Lean. The importer covers a [restricted subset](docs/spec.md#4-scope-of-conversion-and-verification) including direct proof terms, `exact`, supported `calc` blocks, and specific case and induction forms. By default `from-lean` omits a library reference when search recovers the exact proof. Use `--explicit` to retain the original reasons. Set `--budget 0` to disable completion, or use `by auto` to request it on a single calculation step. Unsupported syntax produces an error. Conversion alone does not establish correctness.

## Repair a single step

These commands introduce the error `a < b  by hab` on line 8 of a temporary copy, test a repair, and restore the original step. Steps are numbered `s1`, `s2`, and so on within each declaration. You can also address a named hole such as `by ?first` using `'?first'`, or use a one-based source location such as `line:8`.

```sh
draft=$(mktemp)
sed '8s/≤/</' examples/strict_bound.lath > "$draft"
python3 -m lath inspect "$draft" strict_bound s1
rev=$(python3 -m lath inspect "$draft" strict_bound s1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["revision"])')
python3 -m lath try "$draft" strict_bound s1 'a ≤ b  by hab' --revision "$rev"
python3 -m lath apply "$draft" strict_bound s1 'a ≤ b  by hab' --revision "$rev"
python3 -m lath verify "$draft" --against examples/strict_bound.lath
cmp "$draft" examples/strict_bound.lath
```

- `inspect` returns the goal, variables, assumptions, witnesses, open obligations, and diagnostics as JSON. `search` looks for matching assumptions, [built-in rules and earlier lemmas](docs/reasons.md). It reports inferred arguments, evidence, and any missing premises. Each candidate starts with `verified: false`.
- `try` checks the proof before and after the edit without writing to disk. By default, `apply` writes only if the SHA-256 digest of the entire file matches the requested revision and every declaration verifies after the edit. It preserves trailing comments and line endings. When several holes remain, add `--draft` to both commands. Lean then checks the selected step separately under its local assumptions. Other obligations must remain unchanged. Check `stepAudit.verified` for that result. The entire manuscript still has `verified: false` until the last hole closes.
- `verify --against ORIGINAL` compares two documents, including a Lath file against a Lean original or vice versa. It compares definition bodies as well as signatures. Automatic proofs include `generatedLean` and `lean.expansions`. Add `--expand NAME` to see the Lean proof term or definition with implicit arguments made explicit in `lean.expanded`. Standalone `verify` takes the current statement as its baseline. Keep a separate original to detect earlier changes to the claim.
- `verified` gives the overall verdict. Inspect `statementPreserved`, `obligations`, `lean.status`, `lean.axioms`, and `lean.unapproved` for details. If either list of axioms is unavailable, `axiomDelta` is `null`. `roundtrip` reports separately whether the statement, definition bodies, proof structure, line comments, source text, and axioms survived conversion.

Exit codes are 0 for success, 1 for unsuccessful verification, and 2 for syntax errors, I/O errors, or revision conflicts. Input errors go to standard error. A successful query can still describe an incomplete proof. With `--draft`, exit code 0 can mean that only the selected step passed its audit.

## Further reading

- [Language design, supported grammar and trust boundary](docs/spec.md)
- [Using equality, finding a reason and supplying missing premises](docs/reasons.md)
- [Case splits and induction](docs/branches.md)
- [Original acceptance results and repair transcript](docs/validation.md)
- [Paired evaluation with replayable submissions](docs/evaluation.md)

Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) for changes to this repository.
