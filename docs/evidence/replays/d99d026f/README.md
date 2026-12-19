# Repair replay quarantine

On `d99d026f25dee28dfca69fd90ed1d7f6c0a51135`, run
`python3 tools/qualify.py run A02` in the provisioned source tree with
the release preview. The [complete failed run](A02-failed.txt.gz) includes
the full diagnostic and both linked claim records. Its uncompressed
SHA-256 is `35b327ba1d8d5c82a153d2d457a3d5c8402bddd173a0628e53eb81470b31d81c`.
Use `gzip -dc A02-failed.txt.gz | sha256sum` to check it. No passing report
was produced.

The [project case](../../../../tests/qualification_repairs.py) changes
`Support.one` to 2, takes a fresh snapshot and repairs the first step of
`Main.strict_bound` with `a ≤ b  by hab`. Its replay then requires a
single proof's `resolution` on the response to plain `verify Main.lath`.
Under the [locked verification contract](../../../specification/service.md)
this result contains a project assessment. Each projected proof carries
its own resolution. Checking only the graph status would miss a loss of
evidence for the edited theorem.

Require a manuscript replay and a linked replay on the exact published
snapshot. Check the original step's approved audit against both endpoints
and require both claims, including the untouched definition. Recheck A02,
A04 and U04 before restoring their status.

Two earlier runs on `5e1dbb809abfa49f7b54b7eeeb684d70d501c5cc` also
have no passing report. The [U04 log](U04-initial.txt) shows the failure
of the compatibility group containing the invalid term probe. The
[interrupted D02 transcript](D02-initial.txt) ends during Rust controls.
Its final line has been terminated for display. Neither run contributes
qualification credit.

## Checkpoint evidence

The following additional public checks completed on this checkpoint.
The registered inputs and policies for these seven suites have identical
hashes at `33322e20ab5338ed085fe1ea9c9e68be793dff16`. Use the tested
revision for each integrity replay. The original task reviews retain
their own implementation hashes.

| Report | Cases and transcript | Report SHA-256 |
| --- | ---: | --- |
| [A01](A01.json) | [16](A01.txt) | `9c3b30fe909c1a2b80f0146e3b06deb3249f2f7cd01c2ec6af3e037e0a490490` |
| [D02](D02.json) | [7](D02.txt) | `90e8743751a66548554227f3a901818519eb5bf9e4f3c9dff7c3225ea7ebaee6` |
| [N01](N01.json) | [6](N01.txt) | `c978ca5cad0cb7192428aeaf15d398bac9a2a5291350a7cb1a54f11511363aaf` |
| [P02](P02.json) | [14](P02.txt) | `9a24a69f191f9d330983d17db4c40b5a8da7b9d6998e109e3c4769cd2920c344` |
| [P03](P03.json) | [5](P03.txt) | `4a593ed2f524d370a51e2d3da8281beab4c312036f8563360e8ea7325ccb1a6b` |
| [U02](U02.json) | [9](U02.txt) | `f4d27ee6d0f913cd81418c311acda25aa0fb25bc93b39d62c0845b4d46fcb03c` |
| [U03](U03.json) | [9](U03.txt) | `bf0e3a41e786578b6b2ef3e101e96b95f01ebaa8450081774e65d77081c9419c` |

The [U04 report](U04.json) and [transcript](U04.txt) cover all 15
groups on the same checkpoint as the [repository replay](check-all.txt).
The U04 report SHA-256 is
`415cde879ec5d6b006f307eb4eb288c05f52a3d28e9434f57690574fe0d8135f`.
The compatibility group includes the historical repair and draft. The
separate A02 project case failed outside this group. Requalify U04 on
the corrected test revision, which changes one of its registered inputs.
Do not promote this older report or use concurrent timings for scoring.

Check the [archived files](SHA256SUMS) with
`sha256sum --check SHA256SUMS` from this directory.
