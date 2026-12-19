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
