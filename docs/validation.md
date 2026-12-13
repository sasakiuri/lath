# Initial acceptance test results

These results cover revision `37fda88` on 2026-12-13. The run used Linux x86_64, Python 3.12.14, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0, and Mathlib v4.19.0 (`c44e0c8ee63ca166450922a373c7409c5d26b00b`). The Python code uses only the standard library.

## Reproduction and results

Run these commands from the repository root. The Mathlib cache was unreachable during this run, so we built the required modules from source.

```sh
lake build Mathlib.Data.Real.Basic
python3 -m unittest -v
python3 -m unittest -v tests.lean_integration
python3 -m lath verify examples/strict_bound.lath
python3 -m lath verify examples/larger.lath
```

All **23/23 unit tests** and **5/5 Lean integration tests** passed with no skips. Unit tests simulated an unavailable verifier, an unknown axiom, and conflicting edits. Integration tests ran Lean. For each generated declaration, Lean also checked that it proved the corresponding type restated with explicit universal quantifiers and implications.

| Acceptance criterion | Observed result |
| --- | --- |
| Correct proofs | `strict_bound` and `larger` both returned `verified: true` with zero open obligations. Both depended on `Classical.choice`, `Quot.sound`, and `propext`, with zero unapproved axioms. |
| Incorrect first step | Lath detected the type mismatch for `hab` on line 8. The repaired file matched the original byte for byte. |
| Substituted assumption | Lean accepted the proof after changing both `hab` and the first step to `a < b`. The comparison used by `--against` returned `statementPreserved: false` and `verified: false`. |
| Weaker assumption | Changing `hbc` and the second step to `b ≤ c` yielded only `a ≤ c` and triggered `proof.conclusion_mismatch`. Lean separately verified the counterexample `a = b = c = 0`. |
| Incomplete proof | Inspection showed the goal and assumptions at `?first`. A hole, `sorry`, or `admit` in a required lemma caused verification to fail in each case. Lean accepted the document once the lemma was complete. |
| Round trips | Lean verified all four combinations of two examples and two directions before and after conversion. Statements, proof structure, and axioms matched. The samples were already in canonical form, so their text matched too. Unsupported Lean definitions, axioms, comments, and tactics produced conversion errors. |
| Quantifier order | The witness `x + 1` worked for `∀ x, ∃ y`. Choosing `x + 1` first under `∃ y, ∀ x` triggered `scope.witness`. Lean also verified the refutation obtained by taking `x = y` for any proposed `y`. |

Both refutations were written by hand in [Counterexamples.lean](../tests/Counterexamples.lean). The `verify` command does not search for counterexamples automatically.

## Single-step repair transcript

Following the [repair instructions in the README](../README.md#repair-a-single-step), `inspect` returned this object in `diagnostics[0]`.

```json
{
  "revision": "35c482441f83483f84f72b8b88c0ab8679550a7a0e895b23c1236b75d8b5c9a2",
  "declaration": "strict_bound",
  "source": {"line": 8, "text": "a < b  by hab", "reasonColumn": 15},
  "message": "This step needs a < b. The reason hab proves a ≤ b.",
  "code": "proof.reason_type_mismatch",
  "expected": "a < b",
  "actual": {"reference": "hab", "type": "a ≤ b"},
  "step": "s1",
  "suggestion": {"replaceStepWith": "a ≤ b  by hab", "verified": false}
}
```

1. With this revision and candidate, `try` returned `verified: true` and `applied: false`. The file still contained the incorrect step.
2. With the same input, `apply` verified the proof again and returned `verified: true` and `applied: true`. The new revision was `69c4b8ed2242b0fa0f7cffef9fd3b6207e58b7a9fe516a8b376f895895cdc89d`.
3. Running `verify --against` with the correct example confirmed that the statement matched and the set of axioms was unchanged. The faulty revision failed before Lean ran, so the axiom delta relative to that revision was unknown (`null`).

These functional tests cover the two development examples. The [evaluation plan](spec.md#5-evaluation-plan) also calls for a model comparison with equal budgets, tests on unseen problems, and a reader study. Those evaluations remain open.

## Extended suite

On 2026-12-13, `make check` ran the extended implementation at `dc054f2` with the same Lean, Mathlib and Python versions. All 51 unit tests and 11 Lean integration tests passed without skips. The build and the [paired pilot replay](evaluation.md) also passed.

The integration tests start from both files in each of the five example pairs. They check the statement, definitions, proof structure, line comments, axiom set and Lean verdict before and after conversion. All ten canonical inputs also matched their original text. A separate multiline Lean proof retained its comments and logical content while its formatting changed. Further tests cover an altered definition body, a parameter that shares a definition's name, the explicit Lean proof term, a two-hole editing session, and an eight-declaration round trip exercising the supported real rules.

The tests cover the [documented fragment](spec.md). They do not establish that arbitrary Mathlib files are editable or that readers prefer one syntax. A successful proof establishes the formal claim in the specified environment. The author still needs to check that the formal claim captures the intended mathematics.
