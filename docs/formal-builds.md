# Reproduce the public Lean references

OA02 and RP02 are optional development qualifications. Run them in a
dedicated Linux x86-64 shell. Keep the ordinary Lath toolchain on Lean
4.19.0. The commands below use the development split and do not import
either project into Lath's worker.

## Provision once

Use a directory outside the Lath repository as `LATH_FORMAL_MATH_ROOT`.
Review these exact revisions and their build scripts before provisioning.
The paths in the table are relative to that directory.

| Path | Repository | Commit |
| --- | --- | --- |
| `openai` | [openai/math](https://github.com/openai/math) | `25d68c071b4859f800ddbe07a3d51f37830104d2` |
| `anthropic` | [anthropics/formal-math](https://github.com/anthropics/formal-math) | `6bb031d7ecd6f25331359cd20e5d4333f389da9b` |
| `tools34/comparator` | [leanprover/comparator](https://github.com/leanprover/comparator) | `d03acab154d269c06e60e4de7e4cc85deebff94b` |
| `tools34/lean4export` | [leanprover/lean4export](https://github.com/leanprover/lean4export) | `076e8e57707e813375e8f9da8bf989799ace9680` |
| `tools34/landrun` | [zouuup/landrun](https://github.com/zouuup/landrun) | `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4` |
| `tools34/nanoda` (ISP) | [ammkrn/nanoda_lib](https://github.com/ammkrn/nanoda_lib) | `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` |

Use the native `lean` and `lake` binaries for Lean 4.34.1
(`5045d0056413266e57c625dcd7c365b10e377c52`) on PATH for both project
builds. Configure each dependency tree separately. Both lock Mathlib
at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Keep distinct package
directories and cache roots. In `openai/lean` follow the
[upstream instructions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/README.md)
including `lake update` to apply the published patches. Require an
unchanged manifest afterwards. In `anthropic/isp-hilbert-spaces`
use the committed lock. Provision external objects with
`lake exe cache get` in each project. Retain the original Git objects
of the packages. Only the published OpenAI patches may change them.

Build Comparator with its own Lean 4.34.0 pin using `lake build comparator`.
Build lean4export with Lean 4.34.1 using `lake build lean4export` from
the native release, following the patch-version fallback in the
[upstream script](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/.github/scripts/comparator-check.sh).
Use `cargo build --release --locked` in nanoda for RP02. Put the
landrun binary built from the pinned source in `tools34/bin/landrun`.
Keep these tool repositories clean. Use a trusted installation and
external Mathlib cache. The suite records tool hashes and checks sources
and revisions. It does not bootstrap the compiler or rebuild Mathlib.

## Replay

Start in the Lath repository with native Lean 4.34.1 already on PATH.
The results directory is optional. When present, each suite creates a
new task directory with logs, a JSON report and gzip-compressed raw
inspection records. Use a fresh results directory on each replay.

```sh
t="$LATH_FORMAL_MATH_ROOT/tools34"
export PATH="$t/bin:$t/comparator/.lake/build/bin:$t/lean4export/.lake/build/bin:$t/nanoda/target/release:$PATH"
export LATH_FORMAL_RESULTS="$(mktemp -d)"
python3 tools/qualify.py run OA02 > "$LATH_FORMAL_RESULTS/OA02.json"
python3 tools/qualify.py run RP02 > "$LATH_FORMAL_RESULTS/RP02.json"
```

Each suite verifies the selected Git blobs and the full lock, copies
sources to a new directory and links only the track's provisioned package
tree. It checks the fresh object inventory and the unchanged upstream
comparison in that directory. The project lock, checked sources, package
trees and tools are checked again after the run. No update command is
part of qualification.

* OA02 runs `lake build OAI.Analysis.Daugavet.Main ComparatorChallenges.DaugavetModuli`,
  prints the axioms for all three names, and runs
  `lake env comparator ComparatorChallenges/DaugavetModuli.json`.
  The project disables nanoda.
* RP02 runs `lake build`, `lake env lean scripts/PrintAxioms.lean` and
  `lake env comparator comparator.json`. Require separate successful Lean
  and nanoda verdicts.

[Inspect.lean](../backends/lean/formal/Inspect.lean) runs twice in separate
processes. Each imports one side and rejects imports of the other side's
proofs. RP02 shares only the statement interface. Challenge placeholders
may appear only on the statement side. Compare the checked types using
ordered Core trees with explicit universe levels, application binder
kinds and instance positions. Ignore binder spelling and node sharing.
Compare every theorem's transitive axiom set with both Lean reports.
Record direct type and proof edges, module inventories and the reachable
local declarations. A graph digest hashes the concatenated compact JSON
records in name order, UTF-8 with sorted keys and one LF per record.

The qualification JSON binds the Lath revision, suite inputs and executable
hashes. The transcript links the detailed project report by SHA-256.
Build times, log hashes and binary artifacts can vary between machines.
A reference pass alone earns no Lath entry-point credit.

## Reference proof terms for FM2

The entry-point comparison also uses frozen proof terms. Prepare a
separate build of each original project with the Lake commands above.
Run the inspector from the corresponding Lath revision below. Before
loading a reference, it requires every project object to match the
recorded clean build byte for byte. These commands are solely for
obtaining the expected evidence. No candidate build uses that original
project directory as a module search path.

| Command | Lath revision | Frozen proof report |
| --- | --- | --- |
| `python3 -m tests.formal_proofs RP02` | `d5b5c7ddd96000827ef653e79b18675f98fa8631` | [RP02-proofs.json](evidence/RP02-proofs.json) |
| `python3 -m tests.formal_proofs OA02` | `3aa0fca9a42f0e687972b664e00b52cd41330e7a` | [OA02-proofs.json](evidence/OA02-proofs.json) |

The inspector records ordered proof and statement digests, binder types,
direct bound-variable uses, local instance uses and axiom inventories.
It also records Lean's pretty-printed proof for human review. The digest
covers the checked Core graph, including the implicit arguments and
types hidden by the pretty printer. A changed proof can fail even when
the statement is identical. The original checksums of the full project
reports are carried in the proof reports.

For a separately written supporting proof, also retain the
[original type and dependency graph comparison](evidence/OA02-support.json).
Run this command at Lath revision
`150352bac3b4968a0ae004b73ba4fe509e8e6757` with the original OA02
inspection archive. The uncompressed records must match the SHA-256 in
the reference report.

```sh
python3 -m tests.formal_proofs OA02 --helper OAI.ExactModuli.no_equivalent_auc \
  --graph "$LATH_FORMAL_RESULTS/OA02/LathAudit.jsonl.gz"
```

For the [four original Minimal.Main declarations](evidence/RP02-support.json),
run the parallel inspection on revision
`9d994097c9d14f3171903cf4179be07979d7a9d7`.

```sh
python3 -m tests.formal_proofs RP02 \
  --helper IspMinimal.exists_no_invariant_subspace \
  --helper IspMinimal.ℓ2_separable --helper IspMinimal.ℓ2_not_finiteDimensional \
  --helper IspMinimal.theorem --graph "$LATH_FORMAL_RESULTS/RP02/LathAudit.jsonl.gz"
```

Each target's extra digest stops at the named helpers. It includes every
declaration reached along another path, even if the helper uses that
declaration too. The full dependency and axiom audit still follows every
path through the helper. Its proof may change while its type, owner and
axiom set stay fixed.

## Replaying the Lath entry points

Build the Rust preview and its scalar probe in the Lath checkout. Then
use the separate environment above. Run the following commands from
the Lath root with a fresh results directory.

```sh
cargo build --release --locked --offline --bin lath-preview --example derive_probe
python3 tools/qualify.py run RP03 > "$LATH_FORMAL_RESULTS/RP03.json"
python3 tools/qualify.py run OA03 > "$LATH_FORMAL_RESULTS/OA03.json"
python3 tools/qualify.py run RP04 > "$LATH_FORMAL_RESULTS/RP04.json"
python3 tools/qualify.py run OA04 > "$LATH_FORMAL_RESULTS/OA04.json"
python3 tools/qualify.py run RP05 > "$LATH_FORMAL_RESULTS/RP05.json"
```

Use `target/release/lath-preview library-proof` with the Lath manuscript
on standard input for a read-only view of the generated source, proof
steps and byte mappings. The [language guide](specification/library-proofs.md)
explains the scope and the distinction between local proofs and definitions.

For RP03 isolate the written `not_ISP` proof from
[Solution.lath](milestones/isp-hilbert-spaces/Solution.lath). For OA03 use
both claims in [Main.lath](milestones/Daugavet/Main.lath). Each run writes
the generated Lean file into an empty project in place of the entire
upstream implementation, before any compilation. It rebuilds all project
objects. Only external package trees are linked. It compares each new
body with the archived reference proof and each statement with both
the reference and the independently compiled challenge.

Each subset suite replays its real scalar manuscript against the original
supporting lemma on Lean 4.34.1 in two distinct environments. It
also tests incorrect arguments, forbidden imports and a change that
still passes the kernel. The subset runs make no claim of a complete
upstream comparison. That requires OA04 and RP04 respectively.

RP04 generates all of `Solution` in one pass. It checks every entry
point's type, body, module and dependencies against RP02. It runs the
unchanged `scripts/PrintAxioms.lean` and Comparator with both
kernel checks. The audit lists `Statement` and the 11 retained
`Minimal` modules. The negative cases swap the two applications and
then substitute an otherwise valid concrete-space theorem for the
existential theorem.

OA04 replaces [ExactModuli](milestones/Daugavet/ExactModuli.lath)
and [Main](milestones/Daugavet/Main.lath) in the same build. It
recompiles the 26 retained modules from the pinned sources, compares
all three target statements and proof terms, checks the separately
written supporting proof as described above and requires the unchanged
Comparator verdict. It also specializes a universal formula to a single
value, removes a premise, changes the one-sided modulus, weakens a
positivity assumption and substitutes the wrong unit witness.

RP05 generates [Minimal.Main](milestones/isp-hilbert-spaces/Minimal/Main.lath)
and `Solution` together. It compares the original four supporting
statements and axiom sets and requires the same checked proof terms
for the operator and existential package. The separability and dimension
arguments use a Hilbert basis constructed from the identity isometry.
The tests remove the density step, replace it with orthonormality and
substitute a finite-dimensional space.

Current suites recover each generated manuscript from its Lean text,
module name, aliases and explicit binder roles. A separate grammar
reader compares the ordered syntax of both manuscripts. It ignores
line breaks and spelling differences in theorem keywords, and checks
each referenced alias by its full name. Re-emission must match the
project input byte for byte. The project build checks that common
endpoint. The candidate report contains the hashes of the recovered
source, ordered structure and common Lean output.

The scalar replay keeps the original 4.19 import and binder names.
The 4.34.1 project reports the module rename to
`Mathlib.Basic.Real.Basic` and warns about the two named proof binders
`hb` and `h` in the square lemma's quantified type. The suite checks the
exact warning list, the two bound-variable uses and both proofs supplied
to transitivity. The original uses `LE.le.trans` and the calculation
uses `Trans.trans`. These scalar checks require the same statement and
retain both proof digests. For the reconstructed entry points the suite
also requires equality of the complete checked proof terms.

## Inspect all declarations, including private helpers

[Declarations.lean](../backends/lean/formal/Declarations.lean) reads the
kernel environment of a separately built project. Given an approved
module list, it walks each module's actual constant table. It records
ordered application arguments, universe instantiations, binder visibility,
let dependency, projections, values, constructor and recursor information,
and relevant attributes. The observer drops expression metadata and
erases macro scopes from binder display names only. External identifiers
retain their complete name components. Reading a declaration does not
make it safe to use as evidence.

The [inventory reader](../tools/formal_declarations.py) checks for
cycles, missing operands, open variables, unbound universes, duplicate
declarations and truncation. Its per-root hashes ignore term sharing,
traversal order and binder spelling. They retain binding indices, argument
order and all implicit operands. A changed term can be a valid proof of
the same statement. Compare the statements and audit the dependency
closures in addition to comparing proof hashes.

Lean can produce a separate partial implementation of a recursive
definition for evaluation. Preserve its name, type, flags and dependencies
in the original inventory. Do not give a partial implementation credit
as a proof or allow it in a proof's transitive closure. A candidate must
account for the companion explicitly.

Run the independent record controls with
`python3 -m unittest -v tests.test_formal_declarations`. This format is
internal inspection data. It conveys no verification status.

### Freeze the typed local declarations

Use a provisioned original checkout whose project objects, sources
and packages still match the archived OA02 or RP02 reference build.
Choose fresh output directories outside both projects.

```sh
python3 -m tests.formal_inventory RP02 "$LATH_FORMAL_RESULTS/RP02-library" > rp-library.json
python3 -m tests.formal_inventory OA02 "$LATH_FORMAL_RESULTS/OA02-library" > oa-library.json
```

The [driver](../tests/formal_inventory.py) additionally runs the
[full dependency walker](../backends/lean/formal/Closure.lean.in).
It starts at all local names including declarations unreachable from
the three challenge proofs. For each declaration it compares two
independent readings of the direct dependencies and checks the transitive
axiom set against Lean's own collector. Reachable challenge-root hashes
must also match the earlier reference. The reference contains the
original type and value digests, flags and local and external operands.
Never give it to the code generator as a source of proofs.

The extra graph comparison stops at the exact set of separately replayed
proofs and evaluation companions. The full traversal still includes
their bodies and dependencies. A partial evaluation companion is allowed
for inspection only in a retained upstream module. A replacement must
use its total function for recursive calls. Compare that equation
independently, and forbid uses by any other declaration.

### Recover a manuscript for review

[recover_library](../tools/recover_library.py) is a development command
for importing original evidence into the explicit argument form.
It requires the exact observation digest in the
[typed inventories](evidence/formal-inventories.md). For example, after
capturing RP02, run the following with a new output directory.

```sh
python3 -m tools.recover_library RP02 \
  "$LATH_FORMAL_RESULTS/RP02-library/LathDeclarations.jsonl" \
  "$LATH_FORMAL_RESULTS/finite" Minimal.Blocks Minimal.Slots \
  --supplied IspMinimal.le_of_sq_le
```

Use `--supplied` only when the surrounding project supplies the named
theorem in a separate manuscript. The resulting reference is an
obligation. No theorem or axiom is created by that option. In this
example the [square bound](milestones/SquareBound.lath) must be compiled
and inserted after the imports of Slots. Use the same procedure with
[HalfEnvelope](milestones/HalfEnvelope.lath) in UpperBounds.

Review the drafts before using them. Neither the recovery command nor
the original observer stream is needed to compile a manuscript.

### Check the Kadets–Werner construction

Use the OA02 environment and both release binaries. Each step builds
[ExactModuli and Main](milestones/Daugavet/README.md) from Lath.
OA05 replaces the first seven supporting modules. OA06 also replaces
the ten modules through Recovery. OA07 adds the last nine, leaving
no original OAI source in the solution.

```sh
python3 tools/qualify.py run OA07 > "$LATH_FORMAL_RESULTS/OA07.json"
```

Besides checking the three targets, inspect the inferred instance at
`kwMeasure`. Removing only its registration must prevent synthesis even
with the theorem still in scope. In the second control, reverse the
inequality on the unit vector in the conclusion of
`unit_in_nonempty_slice`, leaving the slice hypothesis and the proof
unchanged. The kernel must reject the changed declaration.

### Two complete builds

The [full-project check](../tests/formal_complete.py) stages selected
files in two temporary directories in succession. It regenerates every
solution source each time. It verifies the entire file list and the
bytes on disk against the frozen inputs and emitter receipts before
starting Lake. The only permitted link is the pinned package directory.
No project objects or build directory may exist at that point. The
second run requires the first directory to have gone away.

For the operator project, use the environment and release binaries above.

```sh
python3 tools/qualify.py run RP08 > "$LATH_FORMAL_RESULTS/RP08.json"
```

Keep both `RP08/report.json` and `RP08-rebuild/report.json` under that
results directory. The generated modules are the eleven files in
`Minimal` and `Solution`. Only `Statement` is shared with the challenge.
The comparator checks the three targets separately from the audit of
the full library. Both checks must pass in both roots.

Lean 4.34.1 stores absolute source paths with persistent linter warnings.
For the square bound, placing the two hypothesis names only in a ∀ type
triggers two unused-variable warnings, even though the calculation uses
both introduced hypotheses. The library emitter checks the previous
scalar emission digest, then moves all four binders to the theorem header
in introduction order. The calculation is byte-identical. The Core witness
check still compares the proof and its operands. We keep the linters on
and compare the raw objects without path normalization.

For the Daugavet project, use a new results directory.

```sh
python3 tools/qualify.py run OA08 > "$LATH_FORMAL_RESULTS/OA08.json"
```

Keep `OA08/report.json` and `OA08-rebuild/report.json`. Both roots
regenerate all 28 modules. The independent challenge file is a separate
build target. The solution cannot import it. Check the three theorem
names and comparator verdicts separately from the full inventory of 493
declarations. Removing the slice witness, adding a hidden copy of Main
or supplying an old FiniteCoordinates object must fail.

For either project, the second report records the digest of the agreed result. Compare
the staged inputs, generated texts, typed observations, object hashes,
axioms, dependency graphs and comparator verdicts on the same host.
Ignore the order in which Lake finished modules and the console log
hashes. Each run still records its own logs. Negative tests use a
separate scratch directory or an in-memory copy.

## The seven-eighths zeta result

For OA09 use the OpenAI revision, Lean 4.34.1, packages and tools above.
Include `lean/OAI/NumberTheory/DirichletL`, both QuasiRiemannHypothesis
challenge files and the original patches in the checkout. Provision
the additional external dependencies from `openai/lean` first.

```sh
lake build PrimeNumberTheoremAnd.Wiener RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.Rellich
```

Return to Lath with the release preview built and the tools on PATH.
This is a long, source-only Lake build with a 24-hour build timeout.
The temporary directory must accommodate the full set of compiled modules.

```sh
export LATH_FORMAL_RESULTS="$(mktemp -d)"
python3 tools/qualify.py run OA09 > "$LATH_FORMAL_RESULTS/OA09.json"
```

The suite checks all 2,926 library headers, plus the independent
challenge, before selecting 2,924 local modules. Only Nonvanishing
is replaced in OA09. Its two Lath manuscripts must round-trip separately.
The build starts without a local object directory. A temporary
`--setup` file contains a copy of the module's transitive import map.
The suite releases each such file after Lean writes the object and Lake
records its trace. Sources, objects, traces and the external cache stay
available throughout the checks.

The first run on `81ff469cbb5854097d4fe31b9acf26ebdfac6a00` reached
all 2,925 objects. The strict comparison then rejected
`OAI.SevenEighths.CenteredMomentEnergyProfiles.lower.eq_def` in
`Energy.WidthInduction` and `Energy.BackwardSourceRanges`. A
[two-branch control](../tests/qualification_oa09.py) reproduces
the difference on a recursive function over the naturals.

For OA09 the origin observer records each private match splitter used
by two realizations of an equation. It checks the exact module of each
helper, safe singleton definition, reducibility hints, level parameters,
type and body. Only then may it replace that private name in the copy.
The equation proofs must agree after this substitution. The active
theorem must still equal a physical occurrence exactly. The test changes
the proof, statement, universe and module order independently. Other
projects and full physical exports keep exact name comparison.

The comparator configuration names one target. Inspect the challenge
and solution with separate Lean processes. Match the complete theorem
type and the actual application to the strict inequality. Adding a
pole exclusion changes the type even when the new proof is valid.
OA10 separately requires regeneration of the supporting modules and
the original comparator.

## The zeta23 interval result

RP09 has a separate compiler, Mathlib and comparison tools. Keep
`anthropic/zeta23` at the same Git revision as ISP. Use native Lean
4.33.0-rc2 (`d8b18978322de05a8f3dba51ef03cf5461676c17`) and the nine
pinned packages under `anthropic/zeta23/.lake/packages`. Mathlib is
`51e6992efd06126df61a496bebf8f49482a4e129`. Provision the matching
cache before running the offline check. Build the release Lath preview
in the ordinary Lath checkout. For a negative control retain the ISP
`Minimal/Main.olean` produced on the RP02 pin at
`anthropic/isp-hilbert-spaces/.lake/build/lib/lean/Minimal/Main.olean`.
Its hash must match the [RP02 object list](evidence/RP02-reference.json).

Use the revisions from the project's [verification script](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/scripts/verify-comparator.sh).
Place the four tool checkouts under `tools33` with the same binary
layout as `tools34`. Keep the project Landrun wrapper executable. The
[pin table](../tools/formal_zeta.py) includes its digest and the
specific revision of each tool, including the robsimmons NanoDa fork.

```sh
t="$LATH_FORMAL_MATH_ROOT/tools33"
export PATH="$t/bin:$t/comparator/.lake/build/bin:$t/lean4export/.lake/build/bin:$t/nanoda/target/release:$PATH"
export LATH_FORMAL_RESULTS="$(mktemp -d)"
python3 tools/qualify.py run RP09 > "$LATH_FORMAL_RESULTS/RP09.json"
```

The qualification checks all source headers before selecting the 117
library modules. Lake builds these, `ChallengeDeps`, the generated
`Solution` and the unchanged `Challenge` in a fresh directory. Allow
up to six hours for the initial build. Inspect the challenge and solution
in separate Lean processes. Compare the checked values of the 15 shared
definitions and the generated helper, then the first target's complete
type, selected proof application and transitive axioms.

Lean can realize the same equation theorem in independent import
branches. The [origin check](../backends/lean/formal/Origins.lean)
compares each occurrence with the first module and the effective
declaration, including its type and proof term. Reconcile the complete
physical inventory before counting reachable declarations by owner.

The cumulative proof is the positive control for the neighboring
statement and a negative control for the interval. Changing either
inequality or substituting the distinct count for the multiplicity
count must invalidate the interval proof. RP09 covers one entry point.
The 17-target comparison and the full Lath dependency build belong
to RP10.

## All 17 zeta23 entry points

With the same pins and a new results directory, run the entry checkpoint.

```sh
export LATH_FORMAL_RESULTS="$(mktemp -d)"
python3 tools/qualify.py run RP10-entry > "$LATH_FORMAL_RESULTS/RP10-entry.json"
```

This replaces the entire upstream `Solution.lean` with the output of
[Results.lath](milestones/zeta23/Results.lath). Inspect both environments
separately and compare all 17 checked types with the frozen challenge.
Check the arguments of each supporting theorem, including the primitive
character evidence and the eight changes of constant. Run the pinned
Comparator configuration unchanged and require both kernel verdicts.

At the pinned revisions, Comparator supplies an outer `--` before the
sandboxed command and the zeta23 wrapper also inserts it. A direct call
stops with `unrecognized Landrun option --` before building the
challenge. The [entry adapter](../tests/zeta-landrun.sh) recognizes the
options emitted by that Comparator revision, removes the outer separator
and invokes the original hash-checked wrapper. The wrapper receives
every sandbox option, command and argument, including the inner `--`
for the export list. Missing or unknown options fail the check.

The report lists the first upstream proofs used by each result. At this
checkpoint Lake still builds the 188 upstream library sources and the
shared interface. A passing entry report alone cannot close RP10. The
full qualification needs a separate build of the local proof dependencies
from Lath.

### Recover the zeta23 library

The [one-way reader](../tools/recover_zeta.py) uses the original
library objects with the 17-result entry solution. Use the zeta23
environment above, the current release preview binary, a fresh results
directory and an absent destination for the recovered manuscripts.

```sh
python3 -m unittest -v tests.formal_zeta_library.Reference.test_targets
observations="$LATH_FORMAL_RESULTS/RP10-library"
cmp "$observations/RP10-library.json" docs/evidence/RP10-library.json
python3 -m tools.recover_zeta "$LATH_FORMAL_MATH_ROOT" \
  "$observations/physical/LathDeclarations.jsonl.gz" "$new_directory"
diff -r "$new_directory/Zeta23" docs/milestones/zeta23/Zeta23
```

The [observers](../tests/formal_zeta_library.py) keep the original
`Zeta23.FromPNTPlus.Tactic.AdditiveCombination` in the build and target
audit. The physical term and dependency walks start at every declaration
in the other 189 modules, including `ChallengeDeps` and `Solution`. Both
walks independently check the copies in the object files. The two lists
of owners and copies must agree byte for byte. The graph rooted at the
17 targets must agree with the separate target audit.

The reader checks the 190-module import graph and the typed fingerprint
of 6,148 physical declarations before writing any source. It preserves
the upstream notices and directories. It only writes the 188 library
manuscripts. Three library modules contributed no declarations. A
fourth supplies elaboration tools. Its 14 declarations have no edges
from the inspected proof terms, so its manuscript keeps exactly its two
imports. A proof depending on any omitted declaration would invalidate
that choice. The independent build must check all names, types, bodies,
dependencies and allowed axioms again.
