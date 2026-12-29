# RP10 input for the library reproduction

This [inventory](RP10-library.json) covers the original zeta23 library at
Anthropic revision `6bb031d7ecd6f25331359cd20e5d4333f389da9b`. It is
the comparison input for the replacement build. It establishes no verdict
on the replacement.

The pilot at Lath `6120041fc68d9fce5382f08d810ddcba9b2d8fc1` built
the 188 original library modules, `ChallengeDeps`, the Lath entry solution
and the unchanged `Challenge`. Lean 4.33.0-rc2 finished all 8,889 Lake jobs.
The solution emitted from [Results.lath](../milestones/zeta23/Results.lath)
had SHA256 `54e59d83774f51b122a754cbe57fe55b822c4191450b387b1c2f6a36ffb5d947`.
The physical inspection and full dependency walk ran separately on those
objects. The first comparator attempt failed on the wrapper separator.
The [entry procedure](../formal-builds.md) documents the replay.

At Lath `8f626522a9b2f5145c7f159e5b3bc2dadce32d81` the
[reference command](../formal-builds.md#recover-the-zeta23-library)
combines the steps. The current physical observer reproduced the earlier
declaration and origin streams byte for byte. The full dependency observer
and the physical observer produced identical origin records. Rechecking
both streams against the separate target audit reproduced the inventory.

| Input or output | SHA256 of uncompressed bytes |
| --- | --- |
| Physical observer | `a9659b1a138b540474821add41b1798881f79ab04794fa144a6230070779614f` |
| Dependency observer | `50a8c55820fabe14a002576dbde403f51b16ead426b861dee3151efca51788ce` |
| LathDeclarations.jsonl | `88ff59e0d9f36dc28da887aab63e58705423f4cdd1983afe3d51590193bae2ee` |
| LathOrigins.jsonl for those 189 modules | `b2f655143ca738d20530b99da2a720f57a2fe5223b08df62f292009c167977d9` |
| LathEdges.jsonl | `795f2ccf92a0113f583ce356734e6d04e883a7fe83c93515a22a486269903caf` |
| LathAudit.jsonl for the entry proofs | `270aa94f27c234cdd129748a2cdb433881f4455a06d9c46e7367f52ae939009f` |
| RP10-library.json | `96c17970e947ac7a388945d4f4e6b6dab0ea59f6c71ccf7678929820709b1758` |

## What the replacement must preserve

The inventory contains 6,114 physical library declarations, 16 shared
definitions and 18 entry declarations. There are 6,108 distinct names.
Lean owns 6,107 in the inspected modules. One theorem has its active owner
in an external package. The observers check all occurrences of a theorem
against the active owner before sharing a single dependency walk. Of the
29 names with copies, 28 occur in more than one inspected module.

The walk visits 75,707 declarations. For each of the 6,108 starting names
a reverse traversal from the allowed axioms agrees with Lean's own axiom
collector. The 72,088 declarations reachable from the 17 targets match
the independent target walk, with graph digest
`a108022b745e59d47368eeb3ae571e607ca26866845dd3461a0978d4820509df`.

The entry audit separately lists all 14 declarations of
`Zeta23.FromPNTPlus.Tactic.AdditiveCombination`. They implement elaboration.
No inspected term reaches them. The replacement must keep the module
and its imports, omit precisely these commands, and pass the same checks
on all 6,148 physical declarations. Even an edge from a library proof
outside the 17 targets to an omitted command would fail the check.
