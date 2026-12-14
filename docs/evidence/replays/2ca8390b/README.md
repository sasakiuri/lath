# Linked declaration collision

On 2026-12-14, during A04 development, the original
[Seed manuscript](../../../../crates/lath/examples/project_conversion/Seed.lath)
from the P03 package fixture failed checked formatting. Reproducing on
`2ca8390bea8fb8a5b116e1a689262b055501f32f` isolated the defect in the
claim projection shared by mathematical tests, lint and paper rendering.
[Both observations](collision.txt) use the same locked snapshot and
executable. The name of the private definition `Number.Base.hidden` was
emitted as `hidden`, which already belongs to the imported environment.
The checker rejected that definition and all five dependents.
`Number.Base.step` was verified. No false proof credit was observed.

To reproduce on that development revision, create a fresh directory
with `Seed.lath` unchanged and a `lath.toml` containing the following.

```toml
schema = 1
[package]
name = "Number"
version = "1.0.0"
```

Use the pinned release-mode preview on the public split.

```sh
target/release/lath-preview build "$root" --lock
target/release/lath-preview test "$root" --json
target/release/lath-preview lint "$root" --json
```

The last two commands exited 1. The retained record includes the byte
hashes of the raw replies and the per-claim states and diagnostics.
The raw digests include measured times and may vary. Expect seven
verified qualified claims in the corrected implementation. The outer
test and lint responses carry no verification authority.

The [U03](U03.json) and [A01](A01.json) transcripts and the
[full repository run](check-all.txt) passed on this revision. The public
tests did not cover this collision. Hold U03, reopen D02 and U02 and
return A04 to pending until D02 is qualified again. The earlier D02
and U02 evidence remains available under [0adf1822](../0adf1822/)
and [90c00d77](../90c00d77/). Preserve the original qualified names,
the P03 source and the rejection of genuinely invalid claims.
