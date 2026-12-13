# Project discovery controls

On revision `0f1c8661529a89fbaf0ad0bb2c4faf2187863e67` place a single file
named `Result.lath` containing `define one : ℕ = 1` and a final LF in an empty
directory outside any project. Add a sibling file containing the two
bytes `{}`, first as `LATH.LOCK` and separately as `Lath.toml`. From that
directory, pipe the JSON below to the provisioned `lath-preview project`
command.

```json
{"target":"Result.lath"}
```

Each invocation exited 0 with origin `standalone`, `complete: true`,
`proofState: "unchecked"` and `verified: false`. The previous discovery
logic only looked for the lowercase names. Its package traversal already
rejected metadata aliases but the standalone branch never entered that
traversal. In both cases the expected result is now a
`package.unsafe_path` error with exit 2. An exact orphan `lath.lock`
continues to fail for a missing manifest.

The public controls also cover mixed-case aliases alongside the canonical
names, a nearer alias hiding a valid parent, a marker outside the selected
project, a broken link, a large directory and an ancestor with search
permission alone. The settings probe and project reader share discovery.
The bounded alternative spelling probes read metadata only.

A preliminary debug build in a busy development environment reached the
120-second subprocess limit on the positive standalone case before the
alias tests. The [development transcript](P02-debug-timeout.txt) records
the interrupted trial. Release builds are required by the registered
suite. In that profile the three focused tests passed with the original
limits, followed by the registered suites. These observations are not
platform performance evidence.
