# Replaying a paired proof evaluation

The runner compares Lath manuscripts and proofs written directly in the supported Lean subset. It rechecks the submitted source, so a model's confidence or a recorded success flag cannot certify a proof. It makes no model calls.

For a comparison of the same proof steps with explicit and omitted theorem names, see the [completion benchmark](completion.md#evaluation). It measures local search and checks both translation directions.

## Protocol

Use the same model, mathematical questions, available lemmas, Mathlib revision, time budget, and token budget for both languages. Start with fresh contexts. Give each author the theorem header and the syntax of its target language. Keep the reference proofs private until all attempts have been collected. Return only the relevant diagnostics when inviting a repair.

| Split | Theorem | Fixed mathematical task |
| --- | --- | --- |
| Practice | `strict_bound` | Deduce `a < c` from `hab : a ≤ b` and `hbc : b < c`. |
| Practice | `larger` | Prove `∀ x : ℝ, ∃ y : ℝ, x < y`. |
| Held out | `sandwich` | Deduce `x < z` from `hxy : x < y` and `hyz : y ≤ z`. |
| Held out | `two_steps` | Deduce `u < t` from `huv : u ≤ v`, `hvw : v ≤ w`, and `hwt : w < t`. |

All free variables in the table are real parameters in order of first occurrence. Preserve their names and the names and order of the hypotheses. The two held-out tasks vary the order and length of the chain. They test transfer within the same mathematical fragment. Once an author has seen their solutions, use fresh questions for a new blind evaluation.

## Running the checks

Run the commands from the repository root after building `Mathlib.Data.Real.Basic`.

```sh
python3 -m benchmarks --check-references
python3 -m benchmarks benchmarks/pilot.json > report.json
python3 -m unittest -v tests.test_benchmark
```

The runner reads reference claims from this checkout. It converts each reference to Lean, compares the parsed structures, verifies both versions, and reports their SHA-256 revisions. Keep the checkout fixed across runs. Every submitted attempt must contain the complete source for one theorem, including its header and the Lean import where applicable. Each goes through the same restricted parser, statement comparison, proof checks, and Lean axiom audit as `verify --against`. A changed statement, open goal, unsupported syntax, or failed check earns no credit.

The following JSON shows the file shape with empty attempt lists. It contains no measured results.

```json
{
  "model": "record the model and version",
  "tokenizer": "record the tokenizer and what was counted",
  "tokenBudget": 1000,
  "timeBudgetSeconds": 300,
  "answers": {
    "lath": {"strict_bound": [], "larger": [], "sandwich": [], "two_steps": []},
    "lean": {"strict_bound": [], "larger": [], "sandwich": [], "two_steps": []}
  }
}
```

Append attempts in chronological order. Each object contains `source` (UTF-8 manuscript string), `tokens` (positive integer), and `seconds` (positive duration). These counters describe that attempt only. The collector must record them externally and use the same measurement method for both languages. Document any excluded tokens or timing estimates. The runner can check the proofs and budget arithmetic but cannot authenticate model metadata, token counts, or timing.

## Interpreting the report

- `firstPass` and `solved` give successes and total questions, respectively on the first attempt and within budget. Missing answers count as failures.
- `repairs` gives repaired questions and initial failures. The pair `[0, 0]` means there were no initial failures and the repair rate is undefined.
- Each task has independent cumulative token and time limits per language. The first over-budget submission counts toward consumption and receives no verification or credit. Do not append attempts after a success or budget exhaustion.
- `checks` counts attempts sent to the verifier, including parse failures. `leanChecks` counts those reaching a Lean verdict. Reference checks are excluded. `tokens` sums the submitted token counts. Per-task records also include elapsed seconds and each attempt's outcome.
- Exit code 0 means every task was solved in both languages, 1 means at least one was unsolved, and 2 signals an invalid run, failed reference check, or unavailable verifier.

## Pilot results, 2026-12-13

The [pilot submissions](../benchmarks/pilot.json) came from two fresh agents using the same model. Each received four questions and format hints in one language. Neither received tool feedback. The per-question limits were 1,000 submitted tokens and 300 seconds. The recorded 38 seconds is an upper bound from dispatch through completion of both batches. It cannot distinguish individual task latencies. Token counts use `o200k_base` on submitted source only, excluding prompts, tool calls, and internal reasoning.

| Language | Split | First pass | Repairs | Solved within budget | Lean checks | Source tokens |
| --- | --- | --- | --- | --- | --- | --- |
| Lath | Practice | 2/2 | 0/0 | 2/2 | 2 | 119 |
| Lean | Practice | 2/2 | 0/0 | 2/2 | 2 | 126 |
| Lath | Held out | 2/2 | 0/0 | 2/2 | 2 | 146 |
| Lean | Held out | 2/2 | 0/0 | 2/2 | 2 | 137 |

All eight submissions passed on the first attempt. The pilot therefore provides no estimate of repair ability. Four short tasks per language give little evidence about performance beyond this fragment. No human reader scores were collected.

## Reader study

For each language, ask independent readers to identify the assumptions and domain, state the conclusion including the quantifier order, and explain the decisive inference or witness. Give one point per correctly explained item. For instance, the decisive fact in `sandwich` is that the first comparison is strict. In `larger`, the witness may depend on the earlier choice of `x`. Counterbalance presentation order and report the three correct-response counts with reader denominators separately from machine scores.
