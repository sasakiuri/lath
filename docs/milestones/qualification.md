# Public qualification evidence v1

Each approved suite has a reviewed entry in [the runner](../../tools/qualify.py).
It fixes the test module, ordered case IDs, extra inputs and executable artifacts.
For the E01 control the six cases exercise the roadmap checker on synthetic
ledgers. The runner treats ledger commands as data. Review the test code and
all dependencies before adding a suite. Include every source, fixture, lock,
adapter, binary and policy used by that suite. Do not allow a fixture to
supply an import path or executable command.

Run from the root of a trusted checkout in a fresh interpreter. Commit the
implementation first. Registered input and policy bytes must match that
commit before and after the run. For development use the ordinary focused
unit tests until the change is ready to record.

```sh
python3 -m unittest -v tests.test_qualification
python3 tools/qualify.py check > /tmp/control.json
python3 tools/qualify.py verify E01 /tmp/control.json "$TRUSTED_SHA256"
```

`check` is the short form of `run E01`. Diagnostics and the file digest go
to standard error. The only successful standard output from a run is one
UTF-8 JSON object followed by LF. A nonzero exit, missing digest, missing
artifact or incomplete output withholds a pass. Retain the command, exit
code, transcript and any counterexamples separately on failure. Never
replace a failed run with a retry. An unregistered suite fails closed.

## Closed JSON schema

The executable validator is `verify`. All fields below are required. No other
fields, duplicate keys or alternate encodings are accepted. Canonical encoding
uses Python JSON sorted keys, one space after each comma and colon, unescaped
Unicode, finite values and one final LF. Digests are lowercase SHA-256 hex
over exact bytes. Use the same encoding for nested data when hashing it.

| Field | Type and constraint |
| --- | --- |
| `version` | Integer 1 |
| `manifest.suite` | Reviewed task ID selected by the operator |
| `manifest.command` | Array of four strings `["python3", "tools/qualify.py", "run", ID]` |
| `manifest.baseCommit` | Full lowercase 40-digit Git commit of the checkout |
| `manifest.environment` | Object with strings `platform` and `python` from the executing host |
| `manifest.cases` | Nonempty ordered array of unique fully qualified test IDs |
| `manifest.inputs` | Map of repository paths to digests including runner and suite source |
| `manifest.binaries` | Map of executable identities to digests including the running `python` |
| `manifest.policy` | Map of evaluation, release and transition documents to digests |
| `started`, `finished` | Ordered UTC timestamps with microseconds and offset `+00:00` |
| `results` | One object per case in order with exact `case` ID and `status` equal to `passed` |
| `resultsSha256` | Digest of canonical `results` |
| `verdict` | String `passed` only if every expected case ran and succeeded |

Recheck saved evidence on its recorded revision and environment using a
digest obtained from a separately trusted record. A hash supplied by the
same untrusted sender cannot authenticate a report. File verification
checks integrity and identity. Replay still requires running the suite.
The E01 sample grants no proof, study, platform or release credit. External
evidence requires a separately pinned signer and signature verification by
the owning suite before acceptance. Keep sealed answers out of this runner.
