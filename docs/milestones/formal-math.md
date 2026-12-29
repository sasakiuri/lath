# Reproduce OpenAI and Anthropic Lean proofs in Lath

Start both projects together. An author should be able to develop the
proofs in Lath, inspect their steps, regenerate each Lean project and pass
its original checks. Each track has three initial theorem targets.

| Stage | [OpenAI math at `25d68c0`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) | [Anthropic formal-math at `6bb031d`](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) |
| --- | --- | --- |
| FM1 | Prove `half_envelope` and establish the DaugavetModuli reference. | Prove `le_of_sq_le` and establish the invariant subspace problem (ISP) reference. |
| FM2 | Replace the three `OAI.ExactModuli` proofs with supporting lemmas available. | Replace the three `Solution` proofs with `Minimal` available. |
| FM3 | Regenerate 28 modules including `Main`. | Regenerate 11 `Minimal` modules and `Solution`. |
| FM4 | Check the zeta nonvanishing theorem for real part greater than 7/8. | Check the 17 zeta23 results. |

Advance OA and RP independently. Close an FM stage only when both tracks
pass. Record scores per project so a missing result cannot be masked by
another project's successes. The scope is the named Lean targets at the
linked revisions. Manuscripts without formalizations are outside the count.

The [ledger](tasks.toml) holds task status and acceptance tests.
The FM milestones come before the general [feature sequence](../../ROADMAP.md#next-feature-milestones)
in planning order. Bring forward the language features needed by each
proof without waiting for the whole library or editor roadmap.

```sh
python3 tools/roadmap.py --features FM1
python3 tools/roadmap.py --task OA01
python3 tools/roadmap.py --task OA02
python3 tools/roadmap.py --task RP01
python3 tools/roadmap.py --task RP02
```

## What runs locally

On a [provisioned development checkout](../installation.md#provision-a-build-machine-once)
with the Rust preview built, run the local checks.

```sh
cargo build --locked --offline --release --bin lath-preview --example derive_probe
python3 -m unittest -v tests.formal_math
python3 tools/qualify.py run OA01
python3 tools/qualify.py run RP01
```

| Local check | What it establishes |
| --- | --- |
| [ModuliExample.lath](ModuliExample.lath) against [ModuliExample.lean](ModuliExample.lean) | Reconstruct [the final assembly of `exact_example`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet/Main.lean#L33-L36) for a fixed witness using a propositional model. |
| Wrong hypothesis | Passing the unit-slice property in the slot for the Daugavet property fails with `proof.implication`. Any conversion between them needs a proof. |
| [HalfEnvelope.lath](HalfEnvelope.lath) and [HalfEnvelope.lean](HalfEnvelope.lean) | The Lath proof uses the two cases at 2. The independent Lean proof distributes the maximum and checks a counterexample to dropping the first branch. |
| [InvariantCases.lath](InvariantCases.lath) against [InvariantCases.lean](InvariantCases.lean) | Lath checks the propositional argument in [the last three lines of the proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L27-L29) against a separately written Lean statement. |
| Wrong right branch | Using the exclusion of the zero subspace to rule out the whole space must fail with `proof.negation`. |
| [SquareBound.lath](SquareBound.lath) and [SquareBound.lean](SquareBound.lean) | Both proofs chain the absolute value bounds. Lean checks a counterexample to removing the sign hypothesis. |

The scalar checks compare the complete ordered Lean types and instance
arguments with separately written Lean proofs. They also compare the
original and reconstructed proof terms after round-trip conversion. The
maximum identity has two different proofs. The square bound uses the
same calculation in both languages. Each qualification suite tests a
Lean-valid change of claim as well as invalid steps.

The local checks use Lath's [Lean 4.19.0 pin](../../lean-toolchain).
They earn **no upstream theorem credit**. In the OpenAI example the
subspace $E$ and the probability instance are already fixed. The proof
uses four properties of $E$ to obtain three conclusions while retaining
the unit-slice property. It still needs a construction of $E$ and the
actual analysis results. In the Anthropic example a subspace $M$ is
already fixed. `Closed` and `Invariant` stand for its
properties. `AtBottom` and `AtTop` stand for $M=\bot$ and $M=\top$.
The Lath goal `⊥` means false. Obtaining the operator, the subspace and
the analytic hypotheses is still part of the full proof.

## FM1 · First lemmas and reference builds

See [isolated reference builds](../formal-builds.md) for the separate
Lean 4.34.1 environment and the OA02 and RP02 commands.

### OpenAI · DaugavetModuli

**OA01.** Port [`OAI.ExactModuli.half_envelope`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet/UpperBounds.lean#L14-L19).
For every real $t$, prove

$$
\frac{t+\max(0,t-2)}{2}=\max\left(\frac{t}{2},t-1\right).
$$

Split at $t=2$ as in the published proof. The left branch reduces to
$t/2$ and the right branch to $t-1$. Keep the unrestricted real binder.
Test equality at the boundary and values on both sides. The independent
local proof distributes the maximum through addition and division.

**OA02.** Use [OpenAI's Lean 4.34.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lean-toolchain) and
[locked dependencies](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lake-manifest.json). The first two projects
share Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Their package
graphs, artifacts and verification settings stay separate. Work in
`lean/` on the [selected library](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet)
and [challenge](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/DaugavetModuli.lean).
The [catalogue](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/formalization.yaml#L1408-L1410) names `exact_example`.
The [Comparator configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/DaugavetModuli.json)
requires all three names below. Use that complete list as the denominator.

Follow the [OpenAI checking instructions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/README.md)
in an isolated, provisioned checkout, selecting
`lake env comparator ComparatorChallenges/DaugavetModuli.json`.
Record the tool versions and confirm the manifest matches the pinned
revision after setup. Only the challenge may contain statement placeholders.
The upstream configuration sets `enable_nanoda` to false. Record its
actual checks without claiming an independent nanoda pass.

### Anthropic · ISP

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

## FM2 · Replace each project's three proofs

### OpenAI · Preserve the same subspace

All three names are in `OAI.ExactModuli`. The [solution module](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet/Main.lean)
imports one of them through its dependency chain. Rebuild that declaration
at [its definition site](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet/ExactModuli.lean#L42)
and invalidate every downstream artifact that contains its old proof.

| Target | Required proof in Lath |
| --- | --- |
| `kadets_werner_existence` (OA03) | Construct the subspace of L¹ and give closedness, infinite dimensionality, measure precompactness, the unit-slice property and the Daugavet property. |
| `exact_example` (OA03) | Install the probability instance, take the same witness from the existence result and apply `exact_main`. Keep all five properties and all three conclusions. |
| `exact_main` (OA04) | Prove both pointwise identities, both identities for the moduli and the obstruction to equivalent asymptotically uniformly convex norms. Preserve every quantifier and instance. |

Require 3/3 matches with the original Comparator settings. Reject changing
the witness, dropping a modulus or replacing a strict inequality with a
weak one. List supporting proof modules still taken from the reference.

### Anthropic · Exclude both trivial subspaces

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

## FM3 · Replace the supporting libraries

### OpenAI · Rebuild all 28 modules

Following the imports from `OAI.Analysis.Daugavet.Main` back to `Model`
gives this build order. Use a separate candidate root and replay the
consumers of each replaced group.

| Task | Modules under `OAI/Analysis/Daugavet/` |
| --- | --- |
| OA05 | `Model`, `Clipping`, `LowerBounds`, `Slices`, `Diameter`, `UpperBounds`, `EquivalentNorm`, `ExactModuli` |
| OA06 | `SliceCharacterization`, `Multipliers`, `TailEstimates`, `SignAverages`, `HeavyTails`, `ProductModels`, `WholeBallCoefficients`, `ProductSeparation`, `WholeBallConcentration`, `Recovery` |
| OA07 | `FiniteCoordinates`, `ProductOperators`, `ProductApproximation`, `Joining`, `Enlargement`, `MeasureDistance`, `Stages`, `ClosedUnion`, `LimitingSlices`, `Main` |

OA08 requires **28/28 solution modules and 3/3 named theorems** from
two clean builds. Match the entire project-local declaration graph,
including private helpers. A missing proof, a cached original object,
an embedded Lean escape or an import from the challenge fails the run.

### Anthropic · Rebuild the operator construction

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

## FM4 · Transfer both workflows to zeta results

### OpenAI · One nonvanishing result

For OA09 use [QuasiRiemannHypothesis.json](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/QuasiRiemannHypothesis.json)
on the OpenAI pin. Match [the exact statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/QuasiRiemannHypothesis.lean)
of `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`. The hypothesis is
$7/8 < \operatorname{Re}(s)$. The extra pole condition in the neighboring
Dirichlet character theorem in [Nonvanishing.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean)
must stay out of this claim.

The [source inventory](../../tools/formal_nonvanishing.py) reads 2,926
DirichletL files and the challenge at the pinned OpenAI revision. Of
these library modules, 2,924 are reachable from Nonvanishing. The two
unreachable modules are Hecke.Nonvanishing and
Hecke.ConditionalNonvanishing. The challenge imports Mathlib independently.
The original theorem roster contains one target. The [character theorem](DirichletL/Character.lath)
and the [zeta theorem](DirichletL/Nonvanishing.lath) supply separate
namespace blocks with the same two imports. Each block must round-trip
through Lath before the two replace the upstream entry module. This
translation alone does not establish a checked proof.

For OA10 regenerate its complete local
proof dependency graph and require 1/1 with the unchanged comparison.
Record this independently of the Daugavet project.

### Anthropic · Seventeen zero-counting results

Use [zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) at the Anthropic revision
with its own Lean `v4.33.0-rc2` and [Mathlib lock](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/lake-manifest.json).
The [project inventory](../../tools/formal_zeta.py) pins the separate
`tools33` checkout, the upstream Landrun wrapper and the 17 names in
comparator order. Read the imports of all 316 library sources, both
challenge files and the solution with [the pinned Lean
parser](../../backends/lean/formal/Imports.lean). Preserve the order and
multiplicity of imports. The first entry point needs 117 library modules
plus `ChallengeDeps` and the new `Solution`. The original 17 results
reach 188 library modules plus those two modules. Build `Challenge`
separately from the solution in both cases.

For RP09 distinguish `two_thirds_on_critical_line` on the interval from
$T$ to $2T$ from its cumulative variant starting at zero. Verify the
quantifiers, real casts and lower bound after exporting the first proof.
The [interval manuscript](zeta23/Solution.lath) names both counting
functions from `ChallengeDeps`. It applies the conditional `Zeta23.thmA₁`
to `Zeta23.zetaEF`, the proof of Weil's explicit formula. Its two imports
leave the challenge and the published Solution out of scope. This is a
library-dependent entry point. Qualification requires the separate pin,
the checked operands and the independent challenge.

For RP10 enumerate the [17 declared targets](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/comparator.json)
and repeat the entry-point and full-dependency checks separately.
Keep project caches and scores apart. The [complete entry manuscript](zeta23/Results.lath)
uses the tangent formula at one and transports the entire quantified
estimate along the resulting equality. The [statement checks](../../tests/formal_results.py)
compare casts, interval endpoints, character hypotheses and coefficients
with the [17 signatures](../evidence/RP09-challenge.jsonl) inspected
during RP09. The saved signatures alone cannot establish the proofs.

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

## Source notices

[ExactModuli.lath](Daugavet/ExactModuli.lath) adapts the two theorems in
[OpenAI's ExactModuli.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet/ExactModuli.lean)
under the [Apache License 2.0](../../LICENSE). The supporting proof
uses the positive one-sided modulus itself as the approximation error.
At the normalized witness the upper bound on the pointwise modulus
would then be strictly smaller than its infimum over all unit centers.

[Main.lath](Daugavet/Main.lath) adapts the two published proofs in
[OpenAI's Main.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet/Main.lean)
to explicit witness fields and ordered arguments under the
[Apache License 2.0](../../LICENSE).

[Minimal/Main.lath](isp-hilbert-spaces/Minimal/Main.lath) adapts
[Anthropic's final operator argument](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Main.lean).
Copyright 2026 Anthropic, PBC, under the [Apache License 2.0](../../LICENSE).
For separability the manuscript uses the canonical Hilbert basis, the
countability of its range and density of its span. For infinite
dimensionality it uses the linear independence of that same orthonormal
family. These proofs use the general results in Mathlib's
`Analysis/InnerProductSpace/l2Space.lean` by Heather Macbeth. See the
[attribution and licence notices](isp-hilbert-spaces/NOTICE).

[Solution.lath](isp-hilbert-spaces/Solution.lath) adapts all three proofs in
[Solution.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean)
to the [library proof extension](../specification/library-proofs.md).
Copyright 2026 Anthropic, PBC, under the [Apache License 2.0](../../LICENSE).
See the [upstream notice](isp-hilbert-spaces/NOTICE) for attribution.

The [zeta23 manuscript](zeta23/Solution.lath) adapts the interval
statement in [Solution.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Solution.lean)
and the application in [Final.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/Final.lean#L296-L298).
Copyright 2026 Anthropic, PBC, under the [Apache License 2.0](../../LICENSE).
The [full manuscript](zeta23/Results.lath) adapts the remaining statements
from the same Solution.lean. It replaces the simplifications at the
Montgomery–Taylor constant with explicit equality transport. The recorded
challenge signatures come from the same revision of Challenge.lean.
See the [upstream notice](zeta23/NOTICE).

The [real scalar extension](../specification/real-scalars.md) is used for
both ports. HalfEnvelope adapts the statement and case analysis in OpenAI's
[UpperBounds.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet/UpperBounds.lean#L14-L19)
under the [Apache License 2.0](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/LICENSE).
It replaces the original arithmetic tactics with explicit equalities and
order arguments.

SquareBound adapts
[Minimal/Slots.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Slots.lean#L179-L184),
Copyright 2026 Anthropic, PBC, by expressing the two steps as a calculation.
The [upstream notice](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/NOTICE)
credits the proof of `le_of_sq_le_sq` in Mathlib's
`Mathlib/Algebra/Order/Ring/Abs.lean`, Copyright (c) 2016 Jeremy Avigad.
All rights reserved. Authors include Jeremy Avigad, Leonardo de Moura and
Mario Carneiro. Both sources are released under the
[Apache License 2.0](../../LICENSE).
