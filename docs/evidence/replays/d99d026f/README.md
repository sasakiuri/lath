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
