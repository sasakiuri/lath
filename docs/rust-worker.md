# Rust client for the pinned Lean adapter

The [Rust worker](../crates/lath/src/worker.rs) implements the [Lean v2
protocol](protocol.md#lean-adapter) for the Linux development checkout.
The preview accepts typed real definitions and the internally constructed
targets of [independent comparison](specification/correspondence.md).
Request the [dependency audit](specification/audit.md) to inspect hidden
constants and check standalone definition units.
It generates requests from checked syntax and mathematical nodes. There is no public method to execute a command, send arbitrary Lean or
load saved evidence as a verdict. The editor API remains at v1.

## Sessions and replay

1. Provision the trusted checkout and run `make backend` before starting
   the client. The Linux host must resolve `lean` to the pinned toolchain.
   The client compares the local Lean toolchain file, Lake manifest and
   adapter sources to their build-time bytes. It constructs `LEAN_PATH`
   from the locked packages in dependency-first order and the local Lake
   build. Starting Lean directly lets the host reap it on cancellation.
   The imported binaries and the host installation remain trusted.
2. Start one `Worker` with a positive exchange timeout up to 3,600 seconds.
   Its first `verify` negotiates versions, capabilities, imports and trust
   level. One mutable borrow covers a single request. A random 63-bit
   starting value from the OS and increasing unsigned 64-bit IDs separate
   sessions and correlate responses. Exhaustion invalidates the session.
3. Each exchange bounds request and response frames to 32 MiB including LF.
   A helper thread performs both pipe operations. The host checks for
   cancellation at intervals of at most 10 ms while waiting. The deadline
   covers blocked writes and reads. The response decoder rejects duplicate
   keys at any nesting level, malformed Unicode, floating-point values,
   unknown fields and mismatched envelopes. The [evidence checks](../crates/lath/src/evidence.rs)
   require the full audit, proof and instance inventory for acceptance.
   A valid reply may still describe rejection or an audit failure.
4. A timeout, cancelled exchange, transport error or invalid response
   discards the session. The host kills the private process group and waits
   for the child. A closed worker cannot verify another declaration. Start
   a new worker explicitly. A previous cancellation handle has no authority
   over its replacement.
5. `Reply` contains the exact request and its validated result. Read them
   through `request()` and `result()` in Rust. These read-only accessors replace
   the mutable preview fields and preserve the serialized shape. Keep the
   original source, toolchain and dependency identities with this record.
   Reparse the original definition and submit it again to replay. Compare
   method, version, parameters and checked records. Fresh IDs and elapsed
   times differ. Never use a matching name as a cache key.

The worker transports evidence. Its caller must compare the mathematical
targets and check the full dependency closure for each proof. No checked definition grants
certification to an entire manuscript.

## Public controls

```sh
make backend
cargo build --locked --offline --release --example worker_probe
python3 -m unittest -v tests.qualification_rust_worker
python3 tools/qualify.py run R03
```

The [fixed probe](../crates/lath/examples/worker_probe.rs) starts Lean,
checks `twiceReal(x) = 2 * x`, starts a second Lean process, checks the
same name with body `x + 1` and then replays the original. The Python
control compares both requests with handwritten expectations and checks
the returned evidence against fresh reference checks, including the
appearance and disappearance of a generated auxiliary proof.

The lifecycle tests use a [fault injector](../tests/worker_peer.py)
available only through private test code. This process never issues an
accepted verdict. One initial process and 100 replacements each answer a
fresh declaration and replay that response on the next request. Every stale
reply must fail. Separate processes inject malformed, truncated, oversized,
duplicate, incorrect-version, stale, incomplete and unknown responses,
process death, timeouts and cancellation. The 100-restart measurement
covers the transport. The real Lean restart is a separate integration check.
