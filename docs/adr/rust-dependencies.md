# Rust dependencies for the source tools

**Decision.** Keep the lexer and expression parser handwritten. Use `serde` with `derive` and `serde_json` for structured output. The prototype needs precise source offsets, a small grammar, and JSON that other tools can read. It does not certify proofs. Adding a parser framework, runtime, or separate diagnostic model now would give us more interfaces to maintain before these requirements settle.

## Candidate review

The table records the non-yanked stable releases reviewed on 2026-12-13. Publication month provides one signal of recent maintenance. The [Cargo compatibility rules](https://doc.rust-lang.org/cargo/reference/semver.html) allow breaking changes on a minor release for these 0.x crates and on a major release for 1.x and later. A stable major version still permits changes to compiler requirements.

Each candidate link points to the release on crates.io. The version, publication date, Rust requirement, and license come from the [registry API](https://crates.io/api/v1/crates/serde). **Deps** counts distinct direct dependency names marked non-optional / optional in the [Cargo index](https://doc.rust-lang.org/cargo/reference/registry-index.html), including build and target-specific entries, excluding dev dependencies. Default features can enable optional entries. The resolved build graph also includes transitive dependencies.

| Candidate | Release month | License | Deps | Decision and trade-off |
| --- | --- | --- | --- | --- |
| Handwritten lexer and parser | Local | Apache-2.0 | 0 / 0 | **Adopt.** Keep control over tokens, byte ranges and error locations. We own precedence, recovery and tests as the grammar grows. |
| [logos 0.16.2](https://crates.io/crates/logos/0.16.2) | 2026-12 | MIT OR Apache-2.0 | 0 / 1 | **Defer.** Generated token matching adds a derive macro by default. Revisit when overlapping patterns become difficult to maintain. |
| [chumsky 0.14.2](https://crates.io/crates/chumsky/0.14.2) | 2026-11 | MIT | 3 / 8 | **Defer.** Combinators and recovery could help with incomplete documents. They introduce generic parser types and the default `stacker` feature for a small expression grammar. |
| [rowan 0.17.0](https://crates.io/crates/rowan/0.17.0) | 2026-08 | MIT OR Apache-2.0 | 5 / 1 | **Defer.** A lossless syntax tree can share unchanged subtrees. First establish which edits need more than tokens and source ranges. |
| [serde 1.0.230](https://crates.io/crates/serde/1.0.230) | 2026-12 | MIT OR Apache-2.0 | 1 / 1 | **Adopt.** Derived serialization keeps output tied to typed records. Accept procedural macro compilation in exchange for less handwritten mapping. |
| [serde_json 1.0.157](https://crates.io/crates/serde_json/1.0.157) | 2026-12 | MIT OR Apache-2.0 | 5 / 2 | **Adopt.** Reuse JSON escaping and encoding. Lath still owns field names and schema compatibility. |
| [clap 4.6.10](https://crates.io/crates/clap/4.6.10) | 2026-11 | MIT OR Apache-2.0 | 1 / 1 | **Defer.** Standard argument handling suffices for the preview. Revisit generated help and validation when the Rust CLI takes over more commands. |
| [miette 7.6.0](https://crates.io/crates/miette/7.6.0) | 2025-04 | Apache-2.0 | 2 / 11 | **Defer.** Rich reports introduce diagnostic traits and default derives. Keep the JSON contract independent of presentation. |
| [ariadne 0.6.0](https://crates.io/crates/ariadne/0.6.0) | 2025-10 | MIT | 2 / 1 | **Defer.** Consider as a rendering adapter for overlapping source labels. Test byte offsets against displayed Unicode columns first. |
| [tokio 1.54.2](https://crates.io/crates/tokio/1.54.2) | 2026-12 | MIT | 1 / 12 | **Defer.** Synchronous processing suits a single request. A persistent Lean service with concurrent I/O and cancellation could justify runtime and feature selection. |
| [rayon 1.12.0](https://crates.io/crates/rayon/1.12.0) | 2026-04 | MIT OR Apache-2.0 | 2 / 1 | **Defer.** Measure independent CPU work before introducing a thread pool. Preserve deterministic diagnostic order. |
| [salsa 0.28.7](https://crates.io/crates/salsa/0.28.7) | 2026-11 | Apache-2.0 OR MIT | 15 / 9 | **Reject this release.** It requires Rust 1.95, above the tested 1.90.0 toolchain, and enables `salsa_unstable` by default. A query database also needs explicit invalidation rules. |
| [proptest 1.12.0](https://crates.io/crates/proptest/1.12.0) | 2026-10 | MIT OR Apache-2.0 | 7 / 7 | **Defer.** Try a dev dependency when generated expressions and shrinking expose cases beyond deterministic fixtures. |
| [insta 1.49.0](https://crates.io/crates/insta/1.49.0) | 2026-10 | Apache-2.0 | 3 / 13 | **Defer.** Explicit assertions cover current output. Snapshots would add a review workflow for expected changes. |
| [criterion 0.8.2](https://crates.io/crates/criterion/0.8.2) | 2026-02 | Apache-2.0 OR MIT | 15 / 6 | **Defer.** Consider statistical microbenchmarks once profiling identifies a hot path. Defaults add plotting and parallelism. |
| [cargo-fuzz 0.13.2](https://crates.io/crates/cargo-fuzz/0.13.2) | 2026-06 | MIT OR Apache-2.0 | 9 / 0 | **Defer.** Run as a separate nightly tool when parser fuzz targets and a regression corpus exist. Keep nightly out of the normal build. |

## Project settings

The [shared Rust resolver](../../crates/lath/src/settings.rs) uses
[toml 1.2.3](https://crates.io/crates/toml/1.2.3+spec-1.1.0) for TOML 1.1
parsing and [sha2 0.11.3](https://crates.io/crates/sha2/0.11.3) for SHA-256.
Their minimum Rust versions are 1.85 and 1.88 respectively. Disable default
features on both. Enable only `parse` and `serde` for `toml` to read standard
tables and distinguish value kinds. Leave TOML writing, insertion-order maps
and unbounded nesting disabled. The locked hash implementation avoids an
external command or a custom cryptographic implementation. Neither a parsed
manifest nor a digest grants trust.

After `cargo build --release --locked --offline`, the preview's `settings`
probe takes a JSON object on stdin with a file or directory `target`, optional
explicit `root` and optional integer `budget`. The result exposes the origin,
absolute root, effective settings, SHA-256 of the exact manifest bytes (null
for standalone files) and SHA-256 of the compact UTF-8 settings JSON with
sorted keys. Relative input paths are interpreted from the caller's working
directory. Settings paths are always relative to the manifest. This read-only
probe does not check a dependency lock or verify a manuscript.

## Locked graph and redistribution

The [manifest](../../crates/lath/Cargo.toml) selects **4 direct dependencies**. The [lockfile](../../Cargo.lock) resolves **25 external packages** including **21 transitive packages**, counting the procedural macro build chain and target-specific `libc` dependency. Reproduce the review from the repository root with a populated Cargo cache.

```sh
cargo tree --locked --offline --target all -e normal,build --format '{p} {l}'
cargo metadata --locked --offline --format-version 1
```

| Declared license | Locked packages |
| --- | --- |
| MIT OR Apache-2.0 | `serde`, `serde_core`, `serde_derive`, `serde_json`, `itoa`, `proc-macro2`, `quote`, `syn` |
| MIT OR Apache-2.0 | `toml`, `serde_spanned`, `toml_datetime`, `toml_parser` |
| MIT OR Apache-2.0 | `sha2`, `cfg-if`, `cpufeatures`, `libc`, `digest`, `block-buffer`, `crypto-common`, `hybrid-array`, `typenum` |
| Unlicense OR MIT | `memchr` |
| MIT | `winnow`, `zmij` |
| (MIT OR Apache-2.0) AND Unicode-3.0 | `unicode-ident` |

These permissive terms allow use with Lath's [Apache-2.0 license](../../LICENSE). Select Apache-2.0 where offered and MIT for `memchr`, `winnow` and `zmij`. When redistributing covered material, retain applicable license texts, copyright notices, attribution and modification notices. The additional [Unicode-3.0](https://spdx.org/licenses/Unicode-3.0.html) condition on `unicode-ident` requires its copyright and permission notice with copies or in accompanying documentation. The review checked the locked crates' declared licenses and bundled license files. Deferred candidates were reviewed at the top level only. Check their resolved graphs and shipped notices before adoption.
