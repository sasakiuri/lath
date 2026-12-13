# Executable scope and obligation fixtures

The [scope interpreter](../../tools/spec_scope.py) applies a bounded set
of [manuscript judgments](language.md) to public [MIR v2](mir.md) graphs.
The [paired manuscripts](judgments.toml) separate a proof error from
a change to the task. This is an executable specification for development.
Every report has `verified` equal to false. A successful local check still
requires independent typed correspondence, Lean kernel evidence and a
complete dependency audit.

## Replay

```sh
python3 -m unittest -v tests.qualification_scope
python3 tools/qualify.py run S03
```

The suite checks each grammatical positive and its exact negative control,
including the location and category of failure. It also checks definition
order, branch scope, witnesses, induction, admissions, transitive dependency
states, approved and unapproved premises, and changes to the frozen task.
Use the explicit source revision in the qualification report when replaying.

```python
from pathlib import Path
from tools.spec_scope import check

source = Path("examples/step_bound.lath").read_bytes().decode()
trial = source.replace("by monotonicity of the successor", "by ih")
report = check(trial, against=source)
assert report["diagnostics"][0]["code"] == "proof.reason_type_mismatch"
assert report["verified"] is False
```

At the successor step `ih` gives k ≤ k + 1. The required claim is
k + 1 ≤ (k + 1) + 1. The diagnostic records both typed terms. Replacing
the target by the first formula changes the baseline.

## Identities and substitution

A variable occurrence refers to its unique binder ID. Scalar literals carry
their declared or uniquely inferred type. A quantifier records its kind,
result type, binder ID, domain and body. Even a vacuous quantifier retains
its domain. Compare bound occurrences by lexical position and free
occurrences by identity when checking a proof application. The separate
baseline comparison preserves authored names and order. It conservatively
compares the significant tokens and syntax of module declarations, imports,
exports, visibility, definitions and ordered statements outside proof blocks.
It ignores trivia. Do not use this comparison as a project fingerprint.

[Simultaneous substitution](../../tools/substitution.py) checks replacement
types, stops under a binder of the replaced name and freshens an internal
binder if it would capture a free variable in an inserted term. Witness
selection uses the scope before introduction. Later uses expand the chosen
term. A local existential elimination adds its witness and property only to
the remaining subproof. For induction, remove the arbitrary natural from
both branches, reject a surviving dependent assumption, substitute zero
in the base and the successor in the step, and add the predecessor
hypothesis only to the step. Each alternative receives a copy of its
parent's scope. Check freshness again when taking a variable or choosing
a witness. An intervening local fact may have claimed that name since
the original quantifier was read. A previously declared closed existential
can supply a witness type, subject to the same proof dependency checks.

The [separate oracle](../../tests/substitution_controls.py) labels every
bound reference with its absolute binding depth before rewriting. It
substitutes only external occurrences on these labeled trees. Compare
this prediction to the labeled output of the rewriter in both insertion
orders. Seed `0x1A7B2026` fixes 10,000 typed cases over both scalar domains,
nested quantifiers, shadowing, arithmetic and natural embeddings. Deliberately
rebind the introduced free identity in each result. Require all 10,000
capture mutations to differ from the prediction and from the valid
alpha-equivalence key. A mismatch fails with seed, case index and input or
mutant. The oracle exercises binding, with separate checks for source-level
shadowing and mixed types.

## Local results and limits

* `pending` records a successful local judgment. `conditional_pending`
  additionally requires listed user axioms. The trusted caller can supply
  explicit fixture approvals as pairs of exact source SHA-256 and axiom
  name. An edit invalidates the approval. A declaration of an approved
  axiom remains labeled `axiom`. A `conjecture` supplies no evidence.
* `incomplete` keeps the first open obligation, unsupported proof form,
  exhausted reduction limit or unfinished dependency visible. A hole
  records its name, step ID, typed goal, active binder IDs and premises.
  A rejected premise or invalid step gives `rejected`. A caller cannot
  upgrade an unfinished or rejected dependency. Check diagnostics for the
  whole snapshot, including task and document changes independent of the
  local declaration state.
* The fixture evaluator stops at the first error per declaration. Its
  dependency lists describe encountered source references, including
  earlier declarations used by those references. Imported environments,
  hidden proof constants and kernel axiom inventories require the full
  checker. Only explicit references can select earlier closed claims.
* For proof comparison reduce local scalar, function, predicate and set
  definitions, function composition and membership in unions and
  intersections. Preserve the written membership and its subject for
  inclusion even if unfolding produces a different connective.
  Bound reduction to 4,096 visited terms per declaration and a maximum
  of 96 active term reductions. Exceeding either bound leaves an explicit
  `scope.limit` result.
  Preserve original syntax for the baseline. The fixtures exercise
  logical rules and direct evidence, case and induction blocks, equality
  and order calculations, reflexivity, adding one, natural nonnegativity
  and successor monotonicity. General completion, explicit Lean applications
  and the remaining mathematical methods require separate replay.
