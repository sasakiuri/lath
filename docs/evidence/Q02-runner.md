# Q02 public input and runner check

Source `af96cb38e897b19fea76aa85b091eabd294f67e4`. These are development
observations only. There is no section C result or G09 approval.

The [clean checkout transcript](replays/af96cb38/public-inputs.txt) records
the release-profile preview hash, 22 controls and two live input checks.
The [checksum inventory](replays/af96cb38/SHA256SUMS) covers this transcript
and the [runner probe](replays/af96cb38/runner.json). Reproduce with the
[public control guide](../release/public-performance.md), including
`tests.test_qualification` and `tools.test_roadmap` in the unit test run.
The release profile used the provisioned local Cargo cache. This was not
a clean build study. Other work ran concurrently.

Both edits preserve all 1,000 declaration signatures, change the selected
proof dependency and restore the original linked graph on reversal. The
100-declaration batch passed compilation. A separate 20-declaration sample
from the same generator verified with no unapproved axioms. The test of
the 50-module graph checks linkage and the expected dependency clients.
It supplies no full-project or incremental verification claim.

## Missing prerequisites

`python3 -m benchmarks.performance` exited 3. The local cgroup enforces
17,179,869,184 bytes. Its filesystem is read-only. Five logical CPUs are
visible under a four-CPU quota. This cannot demonstrate the required
dedicated four-core runner, 32 GiB RAM or fresh whole-tree accounting.
The runner operator needs to supply an offline native Linux x86-64 runner
with local SSD, fixed CPU mode, no competing builds and delegated cgroup
v2 memory accounting or an approved equivalent.

Development must still integrate the serial measurement driver, verify
every workload result and compare audited linked edits against clean
verification. The [existing incremental API](../specification/incremental.md)
returns link-only evidence on packages. The reducer and public fixture
alone must never be registered as a passing suite. Start with the probe
and the public checks above. Run `python3 tools/qualify.py run Q02`
only after the complete implementation and registration have been reviewed.
Keep raw samples, all failures and exact workload and environment hashes.
Require all C limits and zero serial mismatches before advancing.
