# Reproducing the Linux development install

Start with a trusted Git checkout on native Linux x86-64, a local filesystem
and the [provisioned build inputs](../installation.md). Use the recorded
Git revision, including the build scripts. Do not reuse a Cargo target
directory or a prebuilt Lath binary. The reference development environment
is Debian 13, glibc 2.41, Rust and Cargo 1.90.0, Python 3.12.14 and Lean
4.19.0. The [recipe lock](linux-build.json) identifies the actual files.
The signed release image and independent candidate rebuilds remain
separate requirements.

## Prepare an isolated runner

Provision all the archives in [Cargo.lock](../../Cargo.lock) in a single
crates.io sparse registry under `CARGO_HOME`. The Lake packages must
be local Git checkouts at the revisions in
[lake-manifest.json](../../lake-manifest.json). Provision the approved
compiled import objects including the local search adapter before going
offline. All copied objects have independent byte pins in the
[backend inventory](../../crates/lath/package-imports.sha256).
The host compilation is from source. This procedure takes the pinned
Lean distribution and already compiled Lean imports as provisioned
dependencies. It does not rebuild the transitive compiler toolchain.

Provide the native GCC linker toolchain, strace with syscall filtering,
pdfLaTeX with the pinned classes, packages, fonts and format, and
pdftotext. The Lath renderer handles the locked bibliography itself.
The paper test runs two passes with shell escape disabled. There is no
external bibliography command. Allow space for a complete installation,
a fresh build tree, the imported objects, both JSON inventories and the
raw streams from two walkthroughs.
Disconnect the runner from the network after provisioning.

## Compare the two copies

Run from the root with a fresh output directory name. For a full
walkthrough use the second command below with a different output path.
Each invocation performs two complete builds.

```sh
python3 tools/rebuild.py /tmp/lath-inventories
python3 -m tests.rebuild_offline /tmp/lath-walkthrough
```

1. Capture the full source commit. For each build extract a separate
   source archive in a new path, with no Git metadata, build cache,
   home configuration or prior installation. Inventory every tracked
   file by relative name and SHA-256.
2. Use a fresh Cargo home with registry index and verified crate archives.
   Cargo unpacks its own sources. Copy only approved Lake objects and
   licenses. Verify every Lake checkout revision and license blob.
3. Use the dedicated release profile and `distribution` feature, with
   locked offline resolution, one job and incremental compilation off.
   The [installer](../../tools/install.py) maps the source and Cargo roots
   at compilation time. It rejects embedded absolute build roots and
   checks the staged host against its own worker before publication.
4. Require the pinned binary hash, complete installed checksums and
   build and system tool hashes. Store `a.json` and `second-path.json`
   separately. Compare every directory and file, permission bits,
   byte lengths, raw digests and all recorded inputs. Reject links and
   undeclared files. Check again after the walkthrough. The artifacts
   compared are installed trees. No executable, notice or other file
   is rewritten for comparison. Filesystem timestamps, owners and inode
   numbers are outside the tree serialization. No archive is promoted.
5. In the [walkthrough](../../tests/rebuild_offline.py), trace every
   installed command and reject network activity or additional programs.
   Run all ten public manuscripts, the tutorial and negative control,
   checked exchange, a stale and a successful editor trial, a locked
   package diamond and a cited article. Retain the raw logs, both JSON
   inventories and their checksums even on failure. A partial inventory
   provides no successful result.

## Inspect a replay

Keep the command's console output and exit status alongside the fresh
output directory. Inside that directory, check `sha256sum --check SHA256SUMS`
and compare `a.json` and `second-path.json` with `cmp`. Read `run.json` for
the source commit and whether the walkthrough was requested.

Each build has an `install` directory under `a` or `second-path`. Numbered
siblings record installed commands in execution order. Each request
records its argument vector, working directory, isolated environment,
umask setting, deadline and expected exit code. The recorder saves raw
stdin, stdout, stderr and the installed command's syscall trace before
checking the response. A timeout retains available partial streams.
A launch failure may have no trace or output. Inspect `outcome.json` for
the process result and the console log for later assertion failures.
Checksums also cover partial runs, including a zero exit followed by
an invalid trace or proof response. Never infer success from the checksum
list or an individual process exit. Retain failed attempts separately.

Run `python3 -m unittest -v tests.test_rebuild` to exercise changed
bytes with recomputed manifests, altered modes, unexpected objects,
linked files and notice substitutions. Check the
[distribution inventory](rights.md) before considering redistribution.
Two builds on one machine provide a path-independence check. They cannot
stand in for independent native signing or a rights determination.
