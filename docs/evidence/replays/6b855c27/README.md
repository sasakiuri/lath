# Service regression record

The [earlier service](../09bb9449/A01.md) and [repair](../d912c323/A02.md)
reviews refer to their original revisions. The repair implementation
changed the unavailable format diagnostic and dropped the read-only
guidance required by the public transcript. Running
`lath-preview format examples/semantic/methods.lath --json` with the
[f25a8db6 binary](../f25a8db6/format-migration.txt) illustrates the
omission. Both examples require exit 2, an explicit migration error,
the read-only guidance and unchanged files until the formatter ships.

The [earlier lint report](../f25a8db6/U02.json) and
[transcript](../f25a8db6/U02.txt) predate the adversarial
[three-file example](../f25a8db6/lint-before-paths.txt). The entries for
the last file show the owner alone and repeat its full declaration span.
The expanded public dependency test records the complete routes and
the positions of the first uses. During development a separate
calculation also showed a projection alias in the text proposed to the
author. Compare the [intermediate output](lint-calc-before.log) and the
[corrected output](lint-calc-after.log) for the same two-module example
in that test. These two focused development logs carry no qualification
credit. The internal proof evidence still uses the projected IDs.

The [failed attempt](U02-stale.txt) on 6b855c27 ran
`python3 tools/qualify.py run U02` with exit 2 and no report. The
local executable still had the digest of the earlier f25a8db6 binary,
`40b21285abe53a72bf8be29c5befe1aa400ca92bd02064543bd5429766670620`.
The new dependency and mandatory message controls both failed. The
replay procedure explicitly runs
`cargo build --locked --offline --release --bin lath-preview`
on the selected source revision before invoking the suite.

The [empty project output](../45126819/empty-lint.txt) shows a separate
v2 identity failure on the subsequent build. Create a Study project
using the public module fixture manifest and no manuscripts, run
`build DIR --lock`, then run `lint DIR --json` with and without
`--snapshot` followed by 64 zeroes. The stale request returned a
snapshot with zero file revisions. The schema requires a nonempty
revision inventory for any non-null snapshot. Withhold both identity
fields and give the reason when no manuscript is available. Keep
the stale approval error and the distinct empty-target error.
