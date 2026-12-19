# Linux installation inventory and redistribution review

This engineering review covers the [development install](rebuilding.md).
It authorizes no binary distribution. Retain the installed notices for
the executable, libraries, imported objects, adapter and source files.
The [recipe lock](linux-build.json) pins the crate archives, Lake notices,
runtime, build inputs and complete installed checksum inventory. The two
rebuild reports list each source file, tool and installed path separately.

## Rust host

Lath sources, including the Lean adapter and its local compiled object,
use the repository [Apache-2.0 license](../../LICENSE). Preserve
`share/licenses/Lath/LICENSE` and all existing notices. Rust 1.90.0
standard library attribution is in `Rust/COPYRIGHT-library.html` and
`Rust/licenses` under the same license directory. Review the native
compiler runtime exceptions together with the library notices.

[Cargo.lock](../../Cargo.lock) identifies each crates.io source, exact
version, SHA-256 and resolved dependency edges. Use
`https://crates.io/crates/NAME/VERSION` for the published source and
`crates/NAME-VERSION` under the installed license directory for its notices.
The following table covers the complete locked graph, including macros
and target-conditional code. Keep both supplied license files for a
dual-licensed crate. The reviewed choice for these crates is MIT with
the additional Unicode terms where specified.

| Use | Components | License expression |
| --- | --- | --- |
| Direct | serde 1.0.230, serde_json 1.0.157, sha2 0.11.3, toml 1.2.3+spec-1.1.0 | MIT OR Apache-2.0 |
| Serialization and configuration | serde_core 1.0.230, itoa 1.0.19, serde_spanned 1.1.3, toml_datetime 1.1.3+spec-1.1.0, toml_parser 1.1.7+spec-1.1.0 | MIT OR Apache-2.0 |
| Derive and macro support | serde_derive 1.0.230, proc-macro2 1.0.107, quote 1.0.47, syn 3.0.10 | MIT OR Apache-2.0 |
| Identifier tables | unicode-ident 1.0.27 | (MIT OR Apache-2.0) AND Unicode-3.0 |
| Parsing and number formatting | winnow 1.0.5, zmij 1.0.23 | MIT |
| Byte search | memchr 2.8.4 | Unlicense OR MIT |
| Digests and platform support | digest 0.11.3, block-buffer 0.12.2, crypto-common 0.2.2, hybrid-array 0.4.16, typenum 1.20.1, cfg-if 1.0.5, cpufeatures 0.3.2, libc 0.2.191 | MIT OR Apache-2.0 |

## Lean environment

The [Lake lock](../../lake-manifest.json) lists the Git sources and full
commits. Retain each root license in `share/licenses/NAME/LICENSE` and
check its bytes against the Git object. The
[import inventory](../../crates/lath/package-imports.sha256) enumerates
every individual binary with its source package in the path.

| Component | Installed objects | License |
| --- | ---: | --- |
| Lean 4.19.0 | 1,272 compiled modules, one executable and three shared libraries | Apache-2.0 plus bundled terms in Lean/LICENSES |
| Local search adapter | 1 | Apache-2.0 |
| mathlib | 443 | Apache-2.0 |
| aesop | 130 | Apache-2.0 |
| batteries | 66 | Apache-2.0 |
| Qq | 12 | Apache-2.0 |
| plausible | 8 | Apache-2.0 |
| proofwidgets | 7 | Apache-2.0 |
| LeanSearchClient | 4 | Apache-2.0 |
| importGraph | 2 | Apache-2.0 |
| Cli | 0, locked dependency with notice | MIT |

The native Lean distribution includes [LLVM terms and other bundled
licenses](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES).
Preserve the full upstream Lean notice files. The installed subset
excludes the upstream C compiler and CaDiCaL programs. Inspect
`libleanshared.so` for components linked into the binary. An ELF list
of required shared objects alone cannot identify these components.

| Integrated component | Evidence and action |
| --- | --- |
| mimalloc 2.2.3 | The [build pin](https://github.com/leanprover/lean4/blob/v4.19.0/CMakeLists.txt) matches the runtime version 223. Include the [MIT license](https://github.com/microsoft/mimalloc/blob/v2.2.3/LICENSE). |
| libuv 1.48.0 | The [dependency pin](https://github.com/leanprover/lean4/blob/v4.19.0/flake.nix) matches the version reported by the library. Preserve [LICENSE](https://github.com/libuv/libuv/blob/v1.48.0/LICENSE), [LICENSE-extra](https://github.com/libuv/libuv/blob/v1.48.0/LICENSE-extra) and the BSD and ISC notices from [tree.h](https://github.com/libuv/libuv/blob/v1.48.0/include/uv/tree.h) and [inet.c](https://github.com/libuv/libuv/blob/v1.48.0/src/inet.c). |
| GNU MP 6.1.2 | The [Linux build](https://github.com/leanprover/lean4/blob/v4.19.0/script/prepare-llvm-linux.sh) uses a static archive. The [Nix source derivation](https://github.com/NixOS/nixpkgs/blob/0b307aa73804bbd7a7172899e59ae0b8c347a62d/pkgs/development/libraries/gmp/6.x.nix) and provisioned libgmp.a agree on the version. Preserve LGPLv3 and incorporated GPLv3 terms and review source and relinking obligations. |

The [supplement](../licenses/Lean-runtime.txt) travels with the install.
The corresponding local static archive digests used for identification
are `7883a20369b35b0b3012c30a408c07ab03eab0dc912061a93d4caa809c91410c`
for GNU MP and
`f5b243e37f7ef8087e9bc075401bf799f2ae40fa0fbc17d33d8df641e5d91c40`
for libuv. They belong to the provisioned Lean distribution. Neither
archive is a separate file in the installed tree.

## External tools and remaining rights decision

The host uses the native GNU ELF loader, glibc and libgcc runtime. Lean
also uses the system threading, dynamic loading, real-time and math
libraries. Their hashes are in the local profile. No copy of these
system shared libraries, TeX Live, Poppler, strace, Python, Cargo or the
Rust compiler is installed by Lath. The internal bibliography resolver
and LaTeX renderer are Lath sources. Any later distribution of a build
image, bundled paper tools or other payload requires its own inventory.

**Hold redistribution of the combined binary tree.** The release owner
and rights reviewer must establish the exact corresponding sources,
application material and build instructions that permit relinking the
combined Lean library with modified GNU MP, or document another compliant
distribution arrangement for the exact payload. The public upstream
links and notices alone establish no compliant source delivery. Review
all bundled terms against that payload and retain the finding with the
candidate audit. Changes to binaries, sources, notices or delivery
conditions require renewed review. No signed rights clearance is inferred.

## Isolated GNU MP relink study

The [rehearsal](../../tests/relink_offline.py) addresses a technical
question for the rights review. Can the provisioned application material
be linked with another GNU MP implementation while retaining the behavior
of a public Lean worker control? The [Linux input lock](linux-relink.json)
records exact hashes for this experiment. No study binary is installed,
distributed or eligible to replace the authenticated worker.

### Provision once

Use the pinned Linux x86-64 GNU development toolchain and a separate
[offline installation](rebuilding.md). Supply clean checkouts at these
revisions with no generated headers in the source directories.

| Input | Source and files |
| --- | --- |
| Lean | [6caaee84](https://github.com/leanprover/lean4/tree/6caaee842e9495688c1567e78c0e68dbb96942aa) with all headers in `src`, `src/githash.h.in`, `src/util/shell.cpp` and the seven runtime sources below |
| mimalloc | [94036de6](https://github.com/microsoft/mimalloc/tree/94036de6fe20bfd8a73d4a6d142fcf532ea604d9) with `include` and `src` |
| libuv | [e9f29cb9](https://github.com/libuv/libuv/tree/e9f29cb984231524e3931aa0ae2c5dae1a32884e) with `include` |
| C++ headers | Debian bookworm amd64 [libc++-15-dev 1:15.0.6-4+b1](https://deb.debian.org/debian/pool/main/l/llvm-toolchain-15/libc++-15-dev_15.0.6-4+b1_amd64.deb), checked against the signed archive index. Extract into scratch space with `dpkg-deb`. No system install is needed. |
| GNU MP | [6.1.2 source](https://ftp.gnu.org/gnu/gmp/gmp-6.1.2.tar.bz2) for inspection, the provisioned Lean archive for the static control and Debian amd64 `libgmp-dev` and `libgmp10` version `2:6.3.0+dfsg-3` for the development header and dynamic control |

The GNU source archive has SHA-256
`5275bb04f4863a13516b2f39392ac5e272f5e1bb8057b18aec1c9b79d73d8fb2`.
The [helper](../../tools/relink.py) verifies the same digest in the
[Nix derivation](https://github.com/NixOS/nixpkgs/blob/0b307aa73804bbd7a7172899e59ae0b8c347a62d/pkgs/development/libraries/gmp/6.x.nix)
and records the archive's README and license hashes. The upstream README
offers LGPLv3 or later and GPLv2 or later. Retain the current license
review and distribution hold. Matching the upstream archive does not
identify every downstream modification, build option or input to the
actual binary.

### Reproduce offline

Use the checkout root. The first two paths are the full provisioned Lean
toolchain and a private Lath installation. The next three paths are the
source roots. Supply the two original archives and a fresh output path.

```sh
python3 -m unittest -v tests.test_relink
python3 -m tests.relink_offline "$(lean --print-prefix)" "$PREFIX" \
  "$LEAN_SOURCE" "$MIMALLOC_SOURCE" "$LIBUV_SOURCE" \
  "$CXX_HEADERS_DEB" "$GMP_SOURCE_BZ2" "$STUDY_OUTPUT"
```

The [Lean build](https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/src/runtime/CMakeLists.txt)
uses a distinct thread-local storage model for the shared runtime. The
distributed static `libleanrt.a` contains local-exec relocations that a
shared object cannot use. Recompile `alloc`, `interrupt`, `io`, `memory`,
`object`, `stackinfo` and `thread` from `src/runtime` together with
mimalloc's `static.c` using initial-exec storage. Compile the shell entry
point from source. Link these objects with the provisioned Lean archives,
libuv and the C++ runtime. The helper records each command. Check the
dynamic dependencies with `readelf`. Require `libgmp.so.10` only on the
dynamic branch. Both variants identify themselves as `RelinkStudy`.

Check the original installation first. Use the same adapter and pinned
Lean objects on all three runs. Require trust level zero, the exact Core
evidence and dependency closure for a product computed independently in
Python, no axioms and rejection of a product increased by one. Compare
every reply field except validated clocks. Retain the requests, raw
replies, input and object inventories, link commands and library hashes.
The harness invokes Lean directly in private directories. It never
changes or relaxes the installation's file inventory.

These controls do not reproduce the original shared object byte for
byte. They cover one arithmetic worker case. The release owner still
needs to establish the complete corresponding source, application
material, reproducible instructions and an appropriate means of delivery
for the exact combination. The rights reviewer must assess that material
and the recipient's ability to use a modified combination, including the
interaction with executable and import pins. The tested Lath installation
will reject a substituted library. A changed release design requires
fresh qualification and independent review.

### Reproducibility of the controls

Use two fresh build directories and compare all nine object files and
both shared library hashes across the two builds. Set
`SOURCE_DATE_EPOCH=1746069190` from the pinned Lean commit timestamp.
The [allocator version message](https://github.com/microsoft/mimalloc/blob/94036de6fe20bfd8a73d4a6d142fcf532ea604d9/src/options.c#L215)
would otherwise embed the current date and time in the combined library.
The provisioned Clang 15 ignores this environment variable. In the
temporary source tree replace the unique date and time arguments in
the version message with the corresponding UTC literals. Record the
modified file hash and reject any additional clock reference. Compile
the allocator with `-Werror=date-time`. No original source or installed
object is edited. Keep both build inventories. Neither result is an
installed artifact.

### Rebuild the static archive from source

An additional study checks a new GNU MP archive built directly from the
pinned tarball. It needs the same inputs and a fresh destination. Provision
[Debian bookworm amd64 m4 1.4.19-3](https://deb.debian.org/debian/pool/main/m/m4/m4_1.4.19-3_amd64.deb)
with SHA-256 `b2dd7bfca426712416e651bb5ff6dabe7d05e4caebbac61d714dbe261b31e4c3`.
The [builder](../../tools/gmp_rebuild.py) checks the archive, extracts
it privately and checks the executable. The [tool pins](linux-gmp.json)
cover the local GCC, binutils, make and extraction commands. These tools
and all study outputs stay outside the installation.

```sh
python3 -m unittest -v tests.test_gmp_rebuild tests.test_relink
python3 -m tests.relink_offline "$(lean --print-prefix)" "$PREFIX" \
  "$LEAN_SOURCE" "$MIMALLOC_SOURCE" "$LIBUV_SOURCE" \
  "$CXX_HEADERS_DEB" "$GMP_SOURCE_BZ2" "$SOURCE_OUTPUT" --m4 "$M4_DEB"
```

The Lean [Linux release job](https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/.github/workflows/ci.yml#L156-L165)
selects [oldGlibc](https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/flake.nix#L77-L79).
The [locked dependency](https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/flake.lock)
selects the older Nixpkgs revision above. Its GNU MP derivation enables
fat x86 code and position independent code. The Lean override keeps
the static archive. That derivation has no explicit patch list. The
compiler and generic Nix build machinery are also inputs.

The local experiment uses GCC 14 and a static build with C++ enabled.
GCC 14 defaults to `-fno-common`. Use `-fcommon` for the C build to
match the supplied GCC 7 archive's common symbols in `mp_bpl.o` and
`rands.o`. Require every upstream check to pass and the ordered list
of test paths to match its digest. Compare all 629 member names and
824 defined external symbols, including their owning member and type.
Retain both empty members. The local compiler emits a symbol table
even for these members. The supplied objects lack that table.

Link the same application objects once more with the newly built
archive and run the same direct worker comparison. Repeat in a
second clean directory. Require identical outputs across the two
builds of each variant. Symbol agreement does not prove the identity
of machine instructions, upstream build provenance or mathematical
equivalence beyond the checked inputs. The study leaves the installed
artifact pins, distribution hold and independent review unchanged.
