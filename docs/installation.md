# Install Lath on Linux x86-64

The public command is `lath`. The Rust host starts its own pinned Lean
worker and uses the same mathematical services for terminal, editor and
agent requests. This is a development distribution for Linux x86-64 with
glibc. It is still subject to [release qualification](release/v1.0.0.md).

## Provision a build machine once

Use a trusted checkout, Python 3.11 or later, GNU Make, Git, Rust 1.90.0
with its standard library notices and the native Lean 4.19.0 toolchain
with Lake. Put the real Lean installation on PATH. A symlink to its
`bin/lean` works. A version-manager proxy cannot stand in for that binary.
For example, with an already installed elan toolchain, select its
directory with `export PATH="$(dirname "$(elan which lean)"):$PATH"`.
Run from the repository root. Initial provisioning may use the network.

```sh
cargo fetch --locked
lake exe cache get Mathlib.Data.Real.Basic
make backend
```

The [Lake lock](../lake-manifest.json) fixes Mathlib at
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and records the remaining
Lake packages. The [backend inventory](../crates/lath/package-imports.sha256)
fixes the executable, shared libraries, standard library and imported
objects, including the search adapter and Mathlib. A different build of
the same version can have different bytes. Use the pinned artifacts.
Changing a project lock cannot approve a different backend.

## Build and install offline

Choose a fresh directory under an existing parent on a trusted local
filesystem. Allow about 1.5 GB for one installation plus build space.
Use a UTF-8 path without a colon. A space in the path is supported.

```sh
export CARGO_NET_OFFLINE=true
make distribution
make install PREFIX="$PWD/target/lath-local"
(cd target/lath-local && sha256sum --check --quiet SHA256SUMS)
export PATH="$PWD/target/lath-local/bin:$PATH"
lath --help
lath --version
lath doctor --json
```

The installer also builds the host if necessary. It copies the verified
resources, runs a live doctor check with an empty PATH, then publishes
the complete tree with a no-replace rename. It refuses an existing path,
including a link or empty directory. Install an upgrade into a new prefix.
Move the entire tree together, including hidden directories. Do not
modify it while an operation is running. Keep it outside writable projects
and protect it against changes by other users.

| Installed path | Purpose |
| --- | --- |
| `bin/lath` | The only public executable |
| `lib/lath` | Private backend, pinned imports, adapter and policy files |
| `share/licenses` | Project, toolchain and dependency notices |
| `SHA256SUMS` | Relative SHA-256 inventory of every other installed file |

The installed command needs the Linux system libraries and procfs.
It works without Python, Cargo, Lake, a separate Lean installation,
network access or a model. The host resolves its own location and
passes its authenticated sysroot and import paths to Lean. Leave
`LEAN_PATH`, `LEAN_SYSROOT`, `LD_PRELOAD` and `LD_AUDIT` unset.
Do not override the pinned shared libraries through `LD_LIBRARY_PATH`.
External paper processing and bibliography programs are outside this
runtime. The `doc` command produces LaTeX.

## Check a manuscript

Work in a fresh directory outside a project. Write the following UTF-8
text to `Main.lath`, including the final newline.

```text
lemma selfEqual
  let n ∈ ℕ
  show n = n
proof
  by reflexivity
end
```

```sh
lath check Main.lath --json
lath lint Main.lath --json
lath test Main.lath --json
lath audit Main.lath --json
lath verify Main.lath --json
lath ci Main.lath --json
```

All six commands should exit 0 on the same input snapshot. Read
`result.verified` from `verify` for the checked theorem. Inspect the
dependency and axiom inventories in the audit. A successful CI response
has eight passing stages and `verified: false`. To try a negative control
in a separate copy, replace `by reflexivity` with `by ?gap`. Verification
and CI must exit 1 with an open obligation.

For a local project, use the actual directory path. The project resolver
rejects dot components, including a bare `.`. Run the following in the
same directory as the original passing `Main.lath`.

```sh
lath init "$PWD" --name Study --json
lath build "$PWD" --json
lath ci "$PWD" --json
```

Plain `verify Main.lath` now checks the linked project. See
[project setup](specification/setup.md) for lock handling and
[CI](specification/ci.md) for stage evidence. CI never refreshes the lock.

## Move from the previews

Replace the executable name `lath-preview` in the [service examples](specification/service.md)
with `lath`. The two executables have distinct hashes. A project lock
binds the exact compiler, including the internal Cargo package identity
`lath-preview` and its version. After reviewing a compiler or dependency
change, refresh locks explicitly with `lath build "$PWD" --lock --json` in
dependency order. Moving an unchanged distribution preserves its identity.

The [Python oracle archive](baseline/python-oracle-979aec4.tar.gz) contains
the 18 reference package files and license from
`979aec4e7e348fee3384ca8a806e9cb33f372608`. Its SHA-256 is
`d42980b8b94483783676c5cccb73b2151b65e36f13cea799eb625c22ed26a30a`.
Keep that checkout for the original tests and pinned environment.
Python remains a development oracle. The installed host never falls back
to it.

The [field migration table](specification/service.md#migration-from-the-python-preview)
covers v1 streams, v2 envelopes and proof records. In particular, use
`--json` for one-shot v2 results, `serve --protocol 1` for the archived
stream and `--backend worker` for the default verifier. A request for
the legacy reference backend returns `migration.backend`. Use `import`
and `export` for checked exchange. The old `to-lean` and `from-lean`
commands provide unverified previews. Exit 1 means a negative observation,
2 means invalid input or configuration, and 3 means unavailable evidence
or infrastructure failure. Never treat an inconclusive proof as a refutation.

## Replay the installation tests

Keep the original Git history and the provisioned build inputs. The
Linux qualification harness also uses strace with child tracing, syscall
filtering through seccomp and ps.
It checks relocation, rejected substitutions, an isolated home and PATH,
and the [shared command transcripts](specification/toolchain.md).

```sh
make distribution
python3 tools/qualify.py run A05
```
