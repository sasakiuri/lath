# lath
A declarative mathematical language designed to express formal proofs as naturally as mathematicians write them, with bidirectional interoperability with Lean.

## Two proofs to try

[Acceptance test results and repair transcript](docs/validation.md)

This prototype supports two examples over the reals. [strict_bound](examples/strict_bound.lath) chains two inequalities. [larger](examples/larger.lath) proves that every real number has a larger one. Each example has a separate Lean source file. The [initial language design](docs/spec.md) relates each proof to the mathematics on paper and describes the grammar and verification guarantees.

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

### Run the examples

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
python3 -m unittest -v tests.lean_integration
```

`verify` and `roundtrip` treat files ending in `.lean` as Lean input. The converter reports unsupported lines as errors. It accepts a small subset of Lean that excludes definitions, arbitrary programs, and general tactic scripts. Conversion alone does not establish correctness.

### Repair a single step

These commands introduce the error `a < b  by hab` on line 8 of a temporary copy, test a repair, and restore the original step. Steps are numbered `s1`, `s2`, and so on within each declaration. You can also address a named hole such as `by ?first` using `'?first'`.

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

- `inspect` returns the goal, variables, assumptions, witnesses, open obligations, and diagnostics as JSON. `search` looks for matching assumptions, `lt_add_one`, and earlier declarations whose arguments are available under the same names. Each candidate starts with `verified: false`.
- `try` checks the proof before and after the edit without writing to disk. `apply` writes only if the SHA-256 digest of the entire file matches the requested revision and every declaration verifies after the edit. It preserves trailing comments and line endings. To work with several open holes, edit the file directly.
- `verify --against ORIGINAL` compares two documents in the same language. Standalone `verify` takes the current statement as its baseline. Keep a separate original to detect earlier changes to the claim.
- `verified` gives the overall verdict. Inspect `statementPreserved`, `obligations`, `lean.status`, `lean.axioms`, and `lean.unapproved` for details. If either list of axioms is unavailable, `axiomDelta` is `null`. `roundtrip` reports separately whether the statement, proof structure, source text, and axioms survived conversion.

Exit codes are 0 for success, 1 for unsuccessful verification, and 2 for syntax errors, I/O errors, or revision conflicts. Input errors go to standard error. A successful query can still describe an incomplete proof.
