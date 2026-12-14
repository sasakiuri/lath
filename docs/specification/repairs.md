# Repair one proof step

A repair changes one author-selected step while keeping the mathematical
task fixed. Use the [proof service](service.md) to inspect the step and
review its proposed wording. Only an explicit local `apply` can publish
the replacement. No command applies the first suggestion by default.

## Review and approval

The following standalone example uses the
[historical repair transcript](../validation.md#single-step-repair-transcript).
The original `draft.lath` uses `calc`, LF line endings and a final newline.

```text
theorem strict_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  calc
    a < b  by hab
      < c  by hbc
end
```

The hypothesis `hab` gives the non-strict comparison. The second step
still supplies the strict inequality needed for the original conclusion.
Inspect the exact file, then review the trial.

```sh
lath-preview inspect draft.lath strict_bound s1 --json
revision=35c482441f83483f84f72b8b88c0ab8679550a7a0e895b23c1236b75d8b5c9a2
lath-preview try draft.lath strict_bound s1 'a ≤ b  by hab' --revision "$revision" --json
```

The trial leaves the file unchanged. Check the statement comparison,
the verified proof, the dependencies and the review diff. To approve
exactly this replacement, submit it with the original revision.

```sh
lath-preview apply draft.lath strict_bound s1 'a ≤ b  by hab' --revision "$revision" --json
```

The successful revision in this example is
`69c4b8ed2242b0fa0f7cffef9fd3b6207e58b7a9fe516a8b376f895895cdc89d`.
Running the command again with the old revision returns `edit.conflict`.
Never substitute a new revision into a previous approval. Inspect and
review the current file first.

In a project also supply `--snapshot` with the exact proof snapshot from
inspection. Use the same settings and budget, including whether an
override was supplied. A sibling or dependency change can invalidate
approval even when the selected file is unchanged. Neither a trial nor
a repair can refresh a lock.

## Scope and evidence

Each verdict applies to the selected manuscript. A successful project
link does not establish the proofs of any other files. A project repair
relinks the captured package graph with exactly the proposed bytes.
The selected manuscript must be self-contained. Cross-file imports
in either direction require a separate project proof check and prevent
this local repair. A failed module or dependency check prevents writing.

1. Pin the original bytes, file identity, effective configuration and
   dependency snapshot before proof work. The revision is the SHA-256
   of the unmodified UTF-8 bytes. Reload the original mathematical
   claims independently before checking either proof.
2. Select one step by declaration and `sN`, `line:N` or a named hole
   such as `?first`. Refuse ambiguous selections, multiline input,
   control characters, comments and introductions of new premises or
   declarations. Preserve the preceding indentation, trailing whitespace,
   comments, line endings and every byte outside the selected code.
   Replacing a final justification by a comparison can also require
   the calculation header and its indentation. The review diff includes
   the entire inserted text.
3. Reparse the proposed source and replay it from scratch. Compare every
   declaration in order, including visibility, definition bodies,
   assumptions and conclusions. Never take an alternative baseline,
   a saved trial, a proposed Lean program or a client's verdict as
   authorization. Require two matching kernel endpoints and independent
   typed correspondence for a completed manuscript.
4. Recompute the transitive dependency and axiom inventories from both
   checked closure graphs and compare them with the audits. Check the
   source revision, comparison, and approved splice again. Retain the
   dependencies of checked helpers. A missing original inventory makes
   the corresponding delta null. This is expected for the incorrect
   original in the transcript.
5. Revalidate the worker, cancellation state, source and project through
   publication. Use the [Linux storage protocol](repair-storage.md) to
   stage, replace and recheck the exact bytes. A conflict does not grant
   permission to retry with a different input.

## Explicit drafts

With two outstanding reasons `?first` and `?last`, an ordinary repair
of the first still fails verification. Pass `--draft` explicitly to
permit the narrower result. Both documents must have only unfinished
proofs or dependencies on them. Exactly the selected hole must disappear.
All other holes must retain their declaration, step, typed goal, context
and premises. The selected goal and available premises must match the
original. Changing the first comparison from `a ≤ b` to `a ≤ a` would
retarget the next inherited endpoint and blocks a draft repair.

The service separately checks a fresh theorem for that step in the
reconstructed scope. It replays the complete predecessor declarations.
It cannot promote a missing lemma, local derived fact or case witness
to a new assumption. Only the isolated theorem has checked evidence.
A successful draft has `stepAudit.verified: true`, `verified: false`
and `state: "incomplete"`. The remaining obligations stay visible.
The manuscript still fails ordinary verification.

## Replies, cancellation and failures

Read `result.diff.span` as a half-open UTF-8 byte interval of the original.
`before` and `after` in that diff contain the exact replaced and inserted
text. The class is `review`. The enclosing snapshot, revisions and
`result.revision` refer to the original. Use `result.newRevision` and
`result.newSnapshot` for the committed state. Both are null on a rejected
trial. An input or infrastructure error instead returns a null result
and a diagnostic. See the [v2 schema](service.schema.json).

| Exit | Outcome |
| --- | --- |
| 0 | The approved bytes were published. Check `verified` separately for whole-document status. |
| 1 | The proposed proof or isolated draft failed. Inspect the trial, no edit was applied. |
| 2 | Missing approval, stale identity, unsafe path or edit, unchanged replacement, or invalid project. |
| 3 | Cancellation, unavailable evidence, worker failure, write or recovery failure. |

The one-shot CLI treats SIGINT and SIGTERM as cancellation during a
repair. The local Rust entry point `service::apply(args, cancelled)`
takes the same argument vector starting with `apply` and an
`&AtomicBool`. Once cancelled, keep it set until return. The library
does not install signal handlers. Cancellation while checking interrupts
the worker. The final authorization check in the storage transaction
is the commit boundary for cancellation. A later signal cannot revoke
the committed revision. See the storage contract for recovery from
external interference. The JSON Lines service remains read-only.
