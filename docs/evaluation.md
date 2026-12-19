# Evaluation plan for v1.0.0

The [measured baseline](baseline/8e7b9c5.md) covers a provisioned Linux checkout, a small arithmetic corpus and a Rust syntax preview. The [pilot below](#pilot-results-2026-12-13) is historical. **Sections A, B and C set proposed release requirements.** No candidate or blind evaluation has been run. Correctness, usability and performance must each pass independently.

## Freeze before testing

The [qualification runner](milestones/qualification.md) validates registered public suites. Use public inputs for development, Q01 contract review and release performance controls. Exercise K02's independently implemented typed comparison on public examples and mutations. This keeps private cases and reviewer answers out of development and gives no credit toward the scored trials.

Freeze a versioned evaluation manifest at C01 **before any scored execution**. Record its revision and digest with the candidate. A signature on the plan is optional. The manifest fixes task IDs, domains, source and environment hashes, inclusion classes, generators and seeds, proof and axiom oracles, invalid variants, scoring code, timeouts, budgets, machine profiles, platforms, cohort allocation, model revision, prompts, example order and cutoffs for A, B and C. Commit hashes of sealed inputs and a public disjoint development set. Keep the answers outside the development checkout. The custodian checks for shared statements, renamings, equivalent variants and leaked solutions. Require a reviewed independent Lean formalization and label for each case.

Q04 uses public controls only. At C01 verify the manifest against the recorded revision, then check chronology, coverage, hashes, split commitments and exposure review. Check the full public inventory, including grammar, judgment, method and search fixtures and published library catalogs. Require detection of every substitution and split overlap before opening any sealed input or scoring any trial. Exercise rejection with public controls. Missing evidence or a failed check blocks qualification. Keep the blind cases sealed through the rehearsal.

Use equal strata for logic, set theory, number theory, algebra and analysis. Representative tasks include disjunction elimination, image bounds under inclusion, induction over natural sums, products of nonnegative quantities and a bound for a composition of monotone functions. Use exactly specified instances and domains. Preserve genuine generality for library inputs. The [ten pinned Mathlib examples](mathlib-sample.md), checked-in examples, benchmark submissions and close variants are public calibration only. Commission new private problems after the model and teaching material are fixed. Report exposure controls and uncertainty about pretraining. Do not claim that public Mathlib theorems were absent from training.

Use the public split until C01 seals the candidate. The custodian runs C02–C04 on the pinned artifacts. Publish the frozen manifest, per-item outcomes, hashes, environment, raw timings and redacted reader scores with the decision. Report both pooled and per-domain counts. Missing evidence, unexpected backend or runner timeouts, infrastructure errors and unscorable required trials prevent a pass. Deliberately injected faults in A pass only with the required safe response. A participant who exhausts an assigned time or token budget in B records an unsuccessful attempt. Keep every attempt, disclose interruptions and require a reviewed rerun on a fresh sealed split after exposure. Apply identical thresholds and sampling rules. No post-result exclusions, new denominators, cherry-picked seeds or relaxed targets. A protocol defect requires independent review, a new preregistration and disclosure of earlier runs.

## A. Mathematical correctness

Run the full public suite, all ratified production fixtures and the sealed tests. Each supported class must have positive and negative cases. Check the original, intermediate interpretation and regenerated endpoints against the [independent typed baseline](adr/0002-semantic-preservation.md). Save source ranges, expected and actual expressions, dependencies, complete axiom sets and reason codes.

In C02 a reviewer independent of the compiler implementers must write the expected typed signatures, definition bodies, structure choices and allowed dependencies directly in Lean from the mathematical specification. For every judgment form, require at least one valid Lath and Lean pair and one grammatical mutation with a specified semantic difference. Check the Lean originals in the locked environment, compare the candidate with each target and require detection of every mutation for its intended reason. Record authorship, coverage and findings. Never construct expected answers from generated code.

| Frozen workload | Required result on each supported platform |
| --- | --- |
| 100 fresh in-scope complete manuscripts paired with independent Lean originals, 20 per domain | 100/100 accepted and 100/100 preserved in **each** direction. Compare ordered binders, assumptions, conclusions, definitions, elaborated types, instance and coercion choices, proof evidence and axioms. |
| 100 invalid proofs, one per pair | 100/100 rejected for the expected reason. Include wrong premises, branch leakage, witness escape, admission and unfinished dependencies in equal numbers. |
| 200 meaning changes, 20 each to premise, conclusion, binder order, type, body, scope, cast, implicit argument, selected instance and dependency identity | 200/200 detected. Include Lean-valid replacements and correlated mutations of both printers. A parse failure cannot discharge a comparison test. |
| 100 trust and availability faults, ten each for an extra axiom, hidden admission, missing declaration, malformed graph, stale cache, backend outage, timeout, cancellation, worker contamination and stale edit | 0 verified, 100 correct categories, no unauthorized write. Distinguish allowed conditional use from unconditional verification. |
| 10,000 well-typed generated substitution and scope cases, 10,000 malformed source cases, 1,000 project edits | Zero capture or oracle mismatch, zero crashes, zero stale results and complete agreement with clean verification. Retain failing seeds and minimized regressions. |
| Every documented form, both directions, including all legacy aliases and explicit fallback boundaries | 100% of supported inputs checked. Every unsupported case diagnosed at its source. Zero dropped constructs, altered meanings, unintended axioms or hidden obligations. |

All mandatory suites must run, including independently encoded type and body fixtures. One semantic counterexample blocks release regardless of the average. A true theorem proved under a different premise fails the task. Absence of a proof or a backend response gives no refutation.

## B. Practicality and readability

### Conversion and completion

Use the same 100 fresh pairs from A plus **50 distinct pinned Mathlib declarations**, ten per domain, drawn without replacement from precommitted eligible modules. For the latter, six per domain must be within the frozen supported subset. The other four probe boundaries. Preserve section parameters and imports. Score each declaration once at the least natural level needed anywhere in its proof.

| Measure | Numerator and target |
| --- | --- |
| Checked conversion | Count natural plus structured conversions with complete replay and A evidence. Require 100/100 fresh and at least 30/50 Mathlib, including every supported case. |
| Natural reconstruction | Require a checked conversion with mathematical expressions, local facts and reasons throughout, with no backend escape, retained opaque text or low-level proof block. Require at least 85/100 fresh and 20/50 Mathlib, including at least two Mathlib declarations per domain. |
| Fallback and rejection | Report structured, opaque and unsupported counts separately against the original denominators. Opaque retention and rejection receive no conversion credit. Require source recovery for every fallback. |
| Library dependence | On the 100 fresh imports count steps requiring any library identifier or backend tactic once per step. Divide by all proof steps in the frozen paired references. Map fused steps to all source locations. Require at most 10%. Report user-authored local names separately. |
| Proof completion | Mask two preselected mathematical reasons in each fresh manuscript, independently. Use the default 512 work units per step, depth 8 and fixed candidate order. Require at least 170/200 first completions to verify in the original manuscript and at least 30/40 per domain. No model calls. |

A different proof with the same goal may earn completion credit after a fresh audit. Exact evidence preservation is mandatory for conversion. A complete-looking candidate by itself earns neither.

### Readers and authors

Recruit at least **12 independent mathematicians** with recorded experience. Assign each 10 unseen arguments, two per domain, counterbalanced between mathematical Lath and direct Lean. No participant sees the same task twice. Use 60 readings per language for the primary cohort of 12. For each, independently score the three [rubric items](#reader-study) before adjudicating disagreements. Require at least **153/180** points for Lath and **48/60** for the decisive inference. Report the Lean results and paired uncertainty. Separately proofread 10 generated papers, two per domain, against their checked sources. Require zero discrepancies in scope, formulas, cross-references or proof status.

Give the same cohort separate fresh exercises in both languages, one writing and one seeded repair per language per participant, with counterbalanced domain and order. Allow 30 minutes per writing task and 15 per repair. Require at least 9/12 verified Lath submissions in each activity and median times no greater than 20 and 10 minutes respectively. Count unsuccessful attempts at the full limit. Record source tokens and verification calls. Never collect participant identities in the repository.

### Agent generation and repair

Run a separate paired trial on 50 new problems and 50 independently seeded repairs, ten of each per domain per language. Keep fresh contexts, identical math, tool access, documented syntax guides, feedback, model snapshot and inference settings. Use 2,000 submitted source tokens, 600 seconds and at most five checks per task in each arm. Count `o200k_base` tokens over all submitted sources, including retries. Report elapsed wall time, tokens, checks, first-pass success, eventual success and successful repairs per initial failure. Zero initial failures yields an undefined spontaneous repair rate.

Require Lath to solve at least **35/50** generation tasks on first submission, **40/50** within budget and **40/50** seeded repairs with zero changed claims credited. Require median source tokens per generation task at most 1.25 times direct Lean's median. Charge an unsolved task its full token allowance for this comparison. Publish both arms and raw totals. All edits must pass a complete check against the frozen statement. The agent study requires model access and can be omitted during development. Release qualification requires its evidence. Normal compilation, conversion and checking run offline after provisioning.

## C. Performance and memory

Use a dedicated four-core x86-64 Linux runner with 32 GiB RAM, local SSD and fixed CPU mode as the minimum reference class. Freeze exact model, OS, image, toolchains, storage, release flags and limits in the evaluation manifest at C01. For each additional advertised platform predeclare an equivalent native runner and the same budgets. Provision dependencies first. Run serially, offline, with monotonic wall time, no competing builds and no hidden retries. Keep cold processes distinct from physical cold disk reads. Report cache state and all raw samples. Use the nearest-rank 95th percentile, round only for display, and record medians alongside it.

**Proposed upper limits** use the [small baseline](baseline/8e7b9c5.md) for scale and allow headroom for independent checking. Baseline medians do not estimate tail latency. The larger workloads, aggregate memory and incremental limits are engineering targets to validate on public twins before sealing a candidate.

| Measurement | Workload and sample count | P95 limit |
| --- | --- | ---: |
| Cold CLI verification | Fresh process, `strict_bound`, include import and audit, 30 runs | 6 s |
| Worker start / first verified result | 30 new workers, launch to handshake / launch through first result | 15 s / 17 s |
| Warm verification / edit and full recheck | 100 each after one warmup, baseline worker workload | 600 ms / 750 ms |
| Parsing / compilation | 100 warm batches of a fixed 100-declaration file, source to AST / source through emitted Lean before kernel invocation | 100 ms / 1 s |
| Local theorem lookup / Lean semantic lookup | 100 fixed typed goals, measure work through candidate construction in a warm session, exclude the surrounding full audit | 25 ms / 500 ms |
| Forward / reverse translation | 100 warm single-declaration conversions per direction, include original elaboration for reverse, exclude separate endpoint audit | 100 ms / 1 s |
| Full project check | 20 cold runs of 1,000 declarations distributed across 50 modules, including a two-package diamond and all five domains | 180 s |
| Incremental verification | 100 leaf proof edits / 100 dependency edits invalidating exactly ten modules, after warm build | 2 s / 45 s |

Use the **maximum** peak memory over every run. Limit the whole process group including Lean descendants to **4 GiB** on single-file jobs and **8 GiB** on the project. Use a fresh Linux cgroup v2 `memory.peak` per sample or a documented equivalent native metric including descendants. Preserve raw byte counts, allocator and file cache accounting details. A single child's peak cannot certify this limit. A timeout, missing sample, incorrect output, skipped audit, serial mismatch or exceeded budget fails the gate. Compare against the same pinned public workload between development revisions and report regressions separately.

## Historical paired pilot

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
