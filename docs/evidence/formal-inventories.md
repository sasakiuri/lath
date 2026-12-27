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
