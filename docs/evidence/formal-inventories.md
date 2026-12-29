# Typed reference inventories for FM3

Captured on Lath `ed12bcc553f6600baf6bc1d92101021cd94e7648` using
[the reference procedure](../formal-builds.md#freeze-the-typed-local-declarations).
Each original module object matched its [RP02](RP02.md) or [OA02](OA02.md)
archive before and after inspection. The tool, package and source checks
ran on each project separately. Neither inspection emitted warnings.

| Project | Local declarations | Local on challenge paths | All dependencies including locals | Evaluation companions |
| --- | ---: | ---: | ---: | ---: |
| [ISP](RP02-library.json) | 600 | 484 | 55,988 | 5 |
| [DaugavetModuli](OA02-library.json) | 493 | 374 | 46,865 | 1 |

The ISP inventory includes the Statement interface, the eleven Minimal
modules and Solution. The Daugavet inventory covers all 28 solution
modules. Neither includes the challenge. Restricting each full graph to
the three challenge roots reproduces the original dependency checksums
over 55,852 and 46,734 declarations respectively.

For every local name the two direct dependency readings agreed. Traversal
of each axiom's reverse edges agreed with Lean's per-declaration axiom
collector. The six partial implementation companions refer to themselves.
No other declaration uses them. Each has the type of its total parent.
The separate expected digest for a replacement equation redirects only
its recursive reference to that parent. All other operands stay fixed.

## File identity

The archives preserve the observer data with indentation for review.
To compare a fresh capture on the same revision, compare the parsed
objects or serialize with sorted keys and two spaces of indentation.
Keep Unicode unescaped and include a final newline.

| Archive | SHA-256 |
| --- | --- |
| RP02-library.json | `6bd426369369d59769e8d46ad46a66f350654836f8c1ab946b1eecada07c8978` |
| OA02-library.json | `d238f8c680d89e5f6189fae03f97f373697f001e175380b47eb23166a35eef9a` |

These are comparison inputs. They contain no implementation bodies and
do not establish that any replacement passed a build or qualification.

## Rechecking the observer

On `7f2b5c2c8fcc170b266e447bd1cd06fef3c63535` the inventory loader
stopped with `Foreign typed inventory` before a candidate build. It
compared the digest of the current script directly with the original
one. The observer had gained an optional check of repeated theorem
copies and now caches the module table. Both changes affect the script
bytes.

On `ea786a331c0cc9d45f97a5dc043fd1f10e393bec`, rerunning the original
inspection with the current observer matched the 14 ISP objects and 29
Daugavet objects against the pinned archives before and after inspection.
The declaration and dependency streams matched byte for byte for both
projects. All fields of the decoded inventories agreed except the Lath
revision and the script digest.

The [paired observer record](FM3-observers.json) binds the two script
digests to each unchanged archive and both raw streams. Its SHA-256 is
`33b8fb54ca92c32f0408cc35667aa59956a70b951c639109e516c93ee05fed1a`.
A further change to either observer requires a new comparison. The
original qualification reports keep their own tested revisions.

To repeat this comparison on the pinned original trees, use fresh
directories and compare the resulting JSON objects with the archives
above, excluding only `lath` and `sourceSHA256`. Verify those two fields
separately against the paired record.

```sh
python3 -m tests.formal_inventory RP02 "$out/isp" > "$out/isp.json"
python3 -m tests.formal_inventory OA02 "$out/daugavet" > "$out/daugavet.json"
```
