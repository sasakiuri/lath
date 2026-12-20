# Reproduce Anthropic's Lean proofs in Lath

Start with [the invariant subspace problem (ISP)](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces).
A Lath author should be able to develop the three published proofs, inspect
their steps, regenerate the Lean project and pass its original checks.
The first complete lemma to port is a two-step bound on real numbers.
The first headline proof to port is `Solution.not_ISP`.

Use [anthropics/formal-math at `6bb031d`](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) throughout.
The [ledger](tasks.toml) holds task status and acceptance tests.
The FM milestones come before the general [feature sequence](../../ROADMAP.md#next-feature-milestones)
in planning order. Bring forward the language features needed by each
proof without waiting for the whole library or editor roadmap.

```sh
python3 tools/roadmap.py --features FM1
python3 tools/roadmap.py --task RP01
python3 tools/roadmap.py --task RP02
```

## What runs locally

On a [provisioned development checkout](../installation.md#provision-a-build-machine-once)
with the Rust preview built, run the three local checks.

```sh
cargo build --locked --offline --release --bin lath-preview
python3 -m unittest -v tests.formal_math
```

| Local check | What it establishes |
| --- | --- |
| [InvariantCases.lath](InvariantCases.lath) against [InvariantCases.lean](InvariantCases.lean) | Lath checks the propositional argument in [the last three lines of the proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L27-L29) against a separately written Lean statement. |
| Wrong right branch | Using the exclusion of the zero subspace to rule out the whole space must fail with `proof.negation`. |
| [SquareBound.lean](SquareBound.lean) | Lean checks the first target lemma and a counterexample to removing the sign hypothesis. Its Lath proof is RP01. |

The local checks use Lath's [Lean 4.19.0 pin](../../lean-toolchain).
They earn **zero of the three upstream results**. In the Lath example a
subspace $M$ is already fixed. `Closed` and `Invariant` stand for its
properties. `AtBottom` and `AtTop` stand for $M=\bot$ and $M=\top$.
The Lath goal `⊥` means false. Obtaining the operator, the subspace and
the analytic hypotheses is still part of the full proof.

## FM1 · One native lemma and an independent reference

**RP01.** Port [`IspMinimal.le_of_sq_le`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Slots.lean#L183-L184).
Given $a,b\in\mathbb R$, $0\le b$ and $a^2\le b^2$, prove

$$
a \le |a| \le b.
$$

Keep the implicit parameters `{a b : ℝ}`, the order of `hb` and `h`,
and the final goal $a\le b$. Support the absolute value operation and
the general lemmas `le_abs_self` and `abs_le_of_sq_le_sq`. Show how
transitivity uses both inequalities. Removing `hb` fails at $a=1,b=-1$.
A call to the target theorem itself would be circular. Check the exported
lemma on the local pin first and repeat on the project pin in RP03.

**RP02.** Establish the upstream reference in a separate, isolated
workspace. Use [Lean 4.34.1](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/lean-toolchain),
[Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/lake-manifest.json)
and the [project verification tools](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/.github/pins/isp-hilbert-spaces.env).
Keep Lath's default pin and approved imports unchanged. After reviewing
and provisioning the upstream build inputs, follow the
[project instructions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/README.md)
from the project directory. Record the clean Lake build, axiom report,
Comparator and independent nanoda result separately. A successful build
alone leaves the reference incomplete.

Use [Statement.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Statement.lean)
for the meanings of `L2`, `OnL2`, `ISP` and `HilbertSpaceForm`.
[Challenge.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Challenge.lean)
is the trusted statement input to Comparator. Its placeholders must
stay outside the solution's imports and proof dependencies.

## FM2 · Replace the three entry points

Use the exact names from [comparator.json](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/comparator.json).
Generate `Solution.lean` from editable Lath. For this stage only,
the published `Minimal` library can supply the listed results.

| Target | Required proof in Lath |
| --- | --- |
| `Solution.not_ISP` (RP03) | Assume `ISP`. Obtain the operator on ℓ², supply separability and infinite dimensionality, specialize the assumption and extract a nontrivial closed invariant subspace. Derive the two impossible cases. |
| `Solution.onL2` (RP04) | Apply `IspMinimal.exists_no_invariant_subspace` at the stated space and check the exact type against `Statement.OnL2`. |
| `Solution.hilbert_space_form` (RP04) | Use `IspMinimal.theorem` and retain the existential space, its structures, the operator and all hypotheses. |

Compare the [published proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L17-L33)
with each replacement. Record resolved binders, instances, witness types,
branch premises, dependencies and any remaining goals. A missing operation
gets a small failing fixture and a general implementation. Never add a
special rule keyed to one benchmark theorem.

Report **3/3 entry points with the upstream library** only after the
unchanged comparison accepts the generated module. Two of the published
proofs are direct references. This stage alone leaves the operator
construction and limit argument in Lean.

## FM3 · Replace the supporting library

Use [the source modules](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal)
as a dependency map. RP05 starts at the consumer. RP06 and RP07 work up
from the foundations. Remove the corresponding original source and
compiled objects from the candidate as each replacement takes over.

| Task | Modules under `Minimal/` | Result to inspect |
| --- | --- | --- |
| RP05 | `Main` | Combine the embeddings, limit and invariant-subspace argument. Prove separability and infinite dimensionality and package the existential statement. |
| RP06 | `Blocks`, `Slots`, `Lemma1` | Obtain coefficient and norm bounds, a finite-dimensional embedding and the multiplier lemma. |
| RP06 | `Lemma2Setup`, `Lemma2Reach`, `Lemma2Split`, `Lemma2` | Construct the perturbation and prove the reach and splitting properties. |
| RP07 | `Tower`, `Construction`, `Limit` | Build the tower, obtain the limiting operator and show its closed invariant subspaces are trivial. |
| RP08 | All 11 modules and `Solution` | Regenerate every local proof and compare the three claims in two fresh build roots. |

For RP08 retain the original statement interface, external dependencies
and comparison configuration. Build the candidate in isolation from the
reference. Compare each local definition and theorem against the original
typed declaration. Account for helper declarations and resolve the whole
transitive proof dependency graph. Require **11/11 supporting modules
and 3/3 entry points**, plus successful kernel checks, axiom audits and
the unchanged upstream comparison. A single missing declaration, cached
original object, embedded Lean escape, unproved premise or extra axiom
keeps the full-project result open. Test this by removing a supporting
proof and by substituting a stale module.

## FM4 · Transfer to a second project

Use [zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) at the same repository revision
with its own Lean `v4.33.0-rc2` and [Mathlib lock](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/lake-manifest.json).
For RP09 distinguish `two_thirds_on_critical_line` on the interval from
$T$ to $2T$ from its cumulative variant starting at zero. Verify the
quantifiers, real casts and lower bound after exporting the first proof.
For RP10 enumerate the [17 declared targets](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/comparator.json)
and repeat the entry-point and full-dependency checks separately.
Keep project caches and scores apart.

## Evidence to keep

For each run record the source revision, project and tool hashes,
candidate revision, original and reconstructed signatures, local and
external proof dependencies, allowed and observed axioms, comparison
reports and the first unsupported step. Require the existing
[correspondence](../specification/correspondence.md) and
[audit](../specification/audit.md) checks. The published projects allow
only `propext`, `Classical.choice` and `Quot.sound`. Inspect the actual
subset used per declaration. Keep source attribution and licence notices
with any future port.

These public proofs are reproducible development exercises. Exclude them
and their variants from [fresh authorship comparisons](lean-parity.md#acceptance-criteria).
A reproduction result concerns the exact formal statements on the recorded
pins. It does not evaluate the correspondence between a paper and its
formalization.
