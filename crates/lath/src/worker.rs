//! Single-flight client for trusted compiler output on Linux.
//! A successful exchange supplies evidence, never a manuscript verdict.

use crate::{definition::Definition, evidence};
use serde::de::{self, Deserialize, MapAccess, SeqAccess, Visitor};
use serde_json::{json, Map, Value};
use std::fmt;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::{Duration, Instant};

/// Both the import guard and the worker must resolve the same installation.
/// Keep the checkout fallback out of the installed binary. The Cargo test
/// harness exercises development peers. Qualify the installed ELF separately.
#[cfg(any(test, not(feature = "distribution")))]
pub(crate) fn resource_root() -> io::Result<PathBuf> {
    fs::canonicalize(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

#[cfg(all(feature = "distribution", not(test)))]
pub(crate) fn resource_root() -> io::Result<PathBuf> {
    let invalid = || io::Error::other("Expected an installed bin/lath and lib/lath");
    let exe = std::env::current_exe()?;
    if !exe.ends_with("bin/lath") || !exe.is_absolute() {
        return Err(invalid());
    }
    let base = exe.ancestors().nth(2).ok_or_else(invalid)?.join("lib/lath");
    if base.to_str().is_none_or(|p| p.contains(':')) || fs::canonicalize(&base)? != base {
        return Err(invalid());
    }
    Ok(base)
}

const MAX_FRAME: usize = 32 * 1024 * 1024;
const PROTOCOL: u64 = 2;

#[derive(Debug, serde::Serialize)]
pub struct WorkerError {
    pub code: &'static str,
    pub message: String,
}

impl WorkerError {
    fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    fn invalid(message: impl Into<String>) -> Self {
        Self::new("invalid_result", message)
    }
}

impl From<io::Error> for WorkerError {
    fn from(error: io::Error) -> Self {
        Self::new("transport", error.to_string())
    }
}

type Result<T> = std::result::Result<T, WorkerError>;

/// Retain the exact compiler request for comparison and replay. Replaying a
/// definition in a new session always assigns a fresh wire ID.
#[derive(Debug, serde::Serialize)]
pub struct Reply {
    pub(crate) request: Value,
    pub(crate) result: Value,
    #[serde(skip)]
    session: Arc<AtomicBool>,
}

impl Reply {
    pub fn request(&self) -> &Value {
        &self.request
    }

    pub fn result(&self) -> &Value {
        &self.result
    }

    /// The capability never crosses the wire or survives serialization.
    pub(crate) fn precedes(&self, later: &Self) -> bool {
        Arc::ptr_eq(&self.session, &later.session)
            && !self.session.load(Ordering::Acquire)
            && matches!((self.request["id"].as_u64(), later.request["id"].as_u64()),
                        (Some(first), Some(next)) if first < next)
    }
}

#[derive(Clone)]
pub struct Cancellation(Arc<AtomicBool>);

impl Cancellation {
    /// Abort this session only. A replacement has a separate cancellation handle.
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Release);
    }

    fn check(&self) -> Result<()> {
        if self.0.load(Ordering::Acquire) {
            Err(WorkerError::new("cancelled", "Lean exchange cancelled"))
        } else {
            Ok(())
        }
    }
}

type Pipes = (ChildStdin, BufReader<ChildStdout>);

struct Process {
    child: Child,
    pipes: Option<Pipes>,
}

impl Drop for Process {
    fn drop(&mut self) {
        // Kill the private process group before reaping its leader,
        // while its PID cannot be reused.
        unsafe extern "C" {
            fn kill(pid: i32, signal: i32) -> i32;
        }
        let pid = self.child.id() as i32;
        // SAFETY: CommandExt::process_group(0) made this unreaped child the
        // group leader. Linux PIDs are positive and fit i32. SIGKILL is 9.
        unsafe { kill(-pid, 9) };
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

pub struct Worker {
    #[cfg(target_arch = "x86_64")]
    startup: Option<crate::package_environment::Attestation>,
    process: Option<Process>,
    sequence: u64,
    timeout: Duration,
    cancellation: Cancellation,
    ready: bool,
}

impl Drop for Worker {
    fn drop(&mut self) {
        self.close();
    }
}

impl Worker {
    /// Only the development preview may start an unprovisioned worker.
    #[cfg(any(test, not(feature = "distribution")))]
    pub fn start(timeout: Duration) -> Result<Self> {
        Self::start_at(timeout, Path::new("lean"))
    }

    #[cfg(all(feature = "distribution", not(test), target_arch = "x86_64"))]
    pub fn start(timeout: Duration) -> Result<Self> {
        Self::start_provisioned(timeout)
    }

    // A resident session has already authenticated the executable. Never
    // search PATH again between that decision and spawning the worker.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn start_attested(
        timeout: Duration,
        guard: &crate::package_environment::Attestation,
    ) -> Result<Self> {
        let mut worker = Self::start_at(timeout, &guard.executable())?;
        worker.startup = Some(guard.clone());
        Ok(worker)
    }

    /// Bind a project operation to the imports present before Lean starts.
    /// A live development worker may already have loaded different modules.
    #[cfg(target_arch = "x86_64")]
    pub fn start_provisioned(timeout: Duration) -> Result<Self> {
        let unavailable = |e: crate::Error| WorkerError::new("package.environment", e.message);
        let guard = crate::package_environment::Attestation::capture().map_err(unavailable)?;
        let session = Self::start_attested(timeout, &guard)?;
        guard.check().map_err(unavailable)?;
        Ok(session)
    }

    #[cfg(target_arch = "x86_64")]
    pub(crate) fn bound_to(&self, executable: &Path) -> bool {
        self.startup.as_ref().is_some_and(|guard| {
            guard.executable() == executable && guard.check().is_ok() && self.live(executable)
        })
    }

    fn start_at(timeout: Duration, executable: &Path) -> Result<Self> {
        let mut command = Self::lean_command(executable)?;
        command.args(["--run", "backends/lean/Main.lean"]);
        Self::launch(command, timeout)
    }

    /// A single frame on a fresh peer. Lookup cannot change the verifier's
    /// resident environment or supply the program path or its import roots.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn library_query(
        guard: &crate::package_environment::Attestation,
        mut request: Value,
    ) -> Result<Value> {
        let mut command = Self::lean_command(&guard.executable())?;
        command.args([
            "-DwarningAsError=true",
            "--run",
            "backends/lean/Library.lean",
        ]);
        let mut peer = Self::launch(command, Duration::from_secs(120))?;
        peer.exchange(&mut request)
    }

    fn lean_command(executable: &Path) -> Result<Command> {
        // Run Lean directly so it is our child to reap, even on cancellation.
        // Use only the locked search roots in Lake's dependency-first order.
        let root = resource_root()?;
        let manifest = include_bytes!("../../../lake-manifest.json");
        for (name, bytes) in [
            ("lake-manifest.json", manifest.as_slice()),
            (
                "lean-toolchain",
                include_bytes!("../../../lean-toolchain").as_slice(),
            ),
            (
                "backends/lean/Main.lean",
                include_bytes!("../../../backends/lean/Main.lean").as_slice(),
            ),
            (
                "backends/lean/Search.lean",
                include_bytes!("../../../backends/lean/Search.lean").as_slice(),
            ),
        ] {
            if fs::read(root.join(name))? != bytes {
                return Err(WorkerError::new(
                    "version_mismatch",
                    format!("Changed worker input {name}"),
                ));
            }
        }
        let lock: Value = serde_json::from_slice(manifest)
            .map_err(|e| WorkerError::new("version_mismatch", e.to_string()))?;
        let packages = lock["packages"]
            .as_array()
            .ok_or_else(|| WorkerError::new("version_mismatch", "Missing pinned packages"))?;
        let mut paths = Vec::new();
        for package in packages.iter().rev() {
            let name = package["name"]
                .as_str()
                .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric()))
                .ok_or_else(|| WorkerError::new("version_mismatch", "Unknown package path"))?;
            paths.push(format!(".lake/packages/{name}/.lake/build/lib/lean"));
        }
        paths.push(".lake/build/lib/lean".to_string());
        let mut command = Command::new(executable);
        // Lean.findSysroot would otherwise launch another lean through PATH.
        // Use the attested absolute executable and its own sysroot throughout.
        #[cfg(all(feature = "distribution", not(test)))]
        command.env_clear().env("LEAN_SYSROOT", &root);
        command.current_dir(&root).env("LEAN_PATH", paths.join(":"));
        Ok(command)
    }

    fn launch(mut command: Command, timeout: Duration) -> Result<Self> {
        if timeout.is_zero() || timeout > Duration::from_secs(3600) {
            return Err(WorkerError::new(
                "invalid_params",
                "Invalid worker deadline",
            ));
        }
        let mut seed = [0; 8];
        File::open("/dev/urandom")?.read_exact(&mut seed)?;
        let mut child = command
            .process_group(0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let input = child.stdin.take().expect("requested a pipe");
        let output = child.stdout.take().expect("requested a pipe");
        Ok(Self {
            #[cfg(target_arch = "x86_64")]
            startup: None,
            process: Some(Process {
                child,
                pipes: Some((input, BufReader::new(output))),
            }),
            sequence: u64::from_ne_bytes(seed) >> 1,
            timeout,
            cancellation: Cancellation(Arc::new(AtomicBool::new(false))),
            ready: false,
        })
    }

    pub fn cancellation(&self) -> Cancellation {
        self.cancellation.clone()
    }

    // The resident checker holds the unreaped child and its revocation
    // capability. A dead or unobservable worker cannot authorize a cache hit.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn live(&self, executable: &Path) -> bool {
        self.cancellation.check().is_ok()
            && self.process.as_ref().is_some_and(|p| {
                let image = fs::read_link(format!("/proc/{}/exe", p.child.id()));
                if image.as_deref().ok() != Some(executable) {
                    return false;
                }
                let stat = fs::read_to_string(format!("/proc/{}/stat", p.child.id()));
                matches!(
                    stat.as_deref()
                        .ok()
                        .and_then(|s| s.rsplit_once(") "))
                        .and_then(|(_, rest)| rest.as_bytes().first()),
                    Some(b'R' | b'S' | b'D')
                )
            })
    }

    #[cfg(all(test, feature = "qualification", target_arch = "x86_64"))]
    pub(crate) fn launched_as(&self, path: &Path) -> bool {
        use std::os::unix::ffi::OsStrExt;
        self.process.as_ref().is_some_and(|p| {
            fs::read(format!("/proc/{}/cmdline", p.child.id())).is_ok_and(|bytes| {
                bytes.split(|b| *b == 0).next() == Some(path.as_os_str().as_bytes())
            })
        })
    }

    pub fn close(&mut self) {
        // A protocol fault or timeout also revokes outstanding evidence.
        self.cancellation.cancel();
        self.process.take();
    }

    /// Return the actual pinned handshake, never a caller-supplied packet.
    pub(crate) fn capabilities(&mut self) -> Result<Value> {
        if self.process.is_none() {
            return Err(WorkerError::new("closed", "The Lean session has ended"));
        }
        let mut hello = json!({"version": PROTOCOL, "method": "capabilities", "params": {}});
        let result = self.exchange(&mut hello).and_then(|capabilities| {
            evidence::validate_capabilities(&capabilities)
                .map_err(|e| WorkerError::new("version_mismatch", e))?;
            self.cancellation.check()?;
            Ok(capabilities)
        });
        if result.is_err() {
            self.close();
        } else {
            self.ready = true;
        }
        result
    }

    /// Only typed compiler output crosses the boundary. In particular there
    /// is no public path accepting a command, arbitrary Lean text or JSON.
    pub fn verify(&mut self, definition: &Definition) -> Result<Reply> {
        self.verify_generated(definition.request(), true)
    }

    /// Only the compiler and fixed qualification cases supply requests.
    /// Never expose this as an arbitrary Lean input channel.
    pub(crate) fn verify_generated(&mut self, request: Value, definition: bool) -> Result<Reply> {
        if self.process.is_none() {
            return Err(WorkerError::new("closed", "The Lean session has ended"));
        }
        let result = self.submit(request, definition);
        if result.is_err() {
            self.close();
        }
        result
    }

    fn submit(&mut self, mut request: Value, definition: bool) -> Result<Reply> {
        self.cancellation.check()?;
        if request["version"] != PROTOCOL || request["method"] != "verify" {
            return Err(WorkerError::new(
                "invalid_params",
                "Invalid request version or method",
            ));
        }
        evidence::validate_params(&request["params"])
            .map_err(|e| WorkerError::new("invalid_params", e))?;
        if !self.ready {
            self.capabilities()?;
        }
        let result = self.exchange(&mut request)?;
        evidence::validate_result(&result, &request["params"]).map_err(WorkerError::invalid)?;
        if definition
            && result["status"] == "accepted"
            && result["declarations"][0]["kind"] != "def"
        {
            return Err(WorkerError::invalid("Expected a checked definition"));
        }
        self.cancellation.check()?;
        Ok(Reply {
            request,
            result,
            session: self.cancellation.0.clone(),
        })
    }

    fn exchange(&mut self, request: &mut Value) -> Result<Value> {
        self.cancellation.check()?;
        self.sequence = self
            .sequence
            .checked_add(1)
            .ok_or_else(|| WorkerError::new("closed", "Request ID space exhausted"))?;
        request["id"] = self.sequence.into();
        let mut frame =
            serde_json::to_vec(request).map_err(|e| WorkerError::invalid(e.to_string()))?;
        frame.push(b'\n');
        if frame.len() > MAX_FRAME {
            return Err(WorkerError::new("invalid_frame", "Oversize Lean request"));
        }
        let deadline = Instant::now() + self.timeout;
        let process = self.process.as_mut().expect("open session");
        let mut pipes = process.pipes.take().expect("single-flight access");
        // A worker can hang before reading stdin as well as while replying.
        // Move both operations off-thread. Killing the private process group
        // releases blocked pipe I/O before joining the thread on every fault.
        let (tx, rx) = mpsc::sync_channel(1);
        let job = thread::Builder::new().spawn(move || {
            let reply = transact(&mut pipes, &frame);
            let _ = tx.send((pipes, reply));
        })?;
        let outcome = loop {
            if let Err(error) = self.cancellation.check() {
                break Err(error);
            }
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                break Err(WorkerError::new(
                    "timeout",
                    "Lean exceeded the exchange deadline",
                ));
            }
            match rx.recv_timeout(left.min(Duration::from_millis(10))) {
                Ok((pipes, result)) => {
                    process.pipes = Some(pipes);
                    break result;
                }
                Err(mpsc::RecvTimeoutError::Timeout) => continue,
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    break Err(WorkerError::new(
                        "disconnected",
                        "Worker I/O thread stopped",
                    ))
                }
            }
        };
        if outcome.is_err() {
            self.close();
        }
        job.join()
            .map_err(|_| WorkerError::new("transport", "Worker I/O failed"))?;
        let response = outcome?;
        self.cancellation.check()?;
        if Instant::now() >= deadline {
            return Err(WorkerError::new("timeout", "Late Lean reply"));
        }
        decode(&response, self.sequence)
    }
}

fn transact((input, output): &mut Pipes, request: &[u8]) -> Result<Vec<u8>> {
    input.write_all(request)?;
    input.flush()?;
    let mut response = Vec::new();
    output
        .take((MAX_FRAME + 1) as u64)
        .read_until(b'\n', &mut response)?;
    if response.is_empty() {
        return Err(WorkerError::new("disconnected", "Lean closed its output"));
    }
    if response.len() > MAX_FRAME || !response.ends_with(b"\n") {
        return Err(WorkerError::new(
            "invalid_frame",
            "Oversize or incomplete Lean frame",
        ));
    }
    Ok(response)
}

fn decode(response: &[u8], id: u64) -> Result<Value> {
    let Unique(Value::Object(mut envelope)) = serde_json::from_slice(response)
        .map_err(|e| WorkerError::new("transport", e.to_string()))?
    else {
        return Err(WorkerError::new("invalid_envelope", "Expected an object"));
    };
    if envelope.remove("version") != Some(PROTOCOL.into())
        || envelope.remove("id") != Some(id.into())
        || envelope.len() != 1
    {
        return Err(WorkerError::new(
            "invalid_envelope",
            "Mismatched Lean reply",
        ));
    }
    if let Some(Value::Object(error)) = envelope.remove("error") {
        if let (Some(Value::String(code)), Some(Value::String(message))) =
            (error.get("code"), error.get("message"))
        {
            if error.len() == 2 && !code.trim().is_empty() && !message.trim().is_empty() {
                return Err(WorkerError::new(
                    "backend_error",
                    format!("{code}: {message}"),
                ));
            }
        }
        return Err(WorkerError::new("invalid_error", "Malformed Lean error"));
    }
    envelope
        .remove("result")
        .filter(Value::is_object)
        .ok_or_else(|| WorkerError::invalid("Expected a Lean result object"))
}

// serde_json::Value silently keeps the last occurrence of an object key.
// Decode recursively with serde's normal depth limit and integer numbers only.
pub(crate) struct Unique(pub(crate) Value);

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: de::Deserializer<'de>>(de: D) -> std::result::Result<Self, D::Error> {
        struct Node;
        impl<'de> Visitor<'de> for Node {
            type Value = Unique;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a worker protocol value")
            }
            fn visit_unit<E>(self) -> std::result::Result<Unique, E> {
                Ok(Unique(Value::Null))
            }
            fn visit_bool<E>(self, v: bool) -> std::result::Result<Unique, E> {
                Ok(Unique(v.into()))
            }
            fn visit_u64<E>(self, v: u64) -> std::result::Result<Unique, E> {
                Ok(Unique(v.into()))
            }
            fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<Unique, E> {
                if v.contains('\0') {
                    return Err(E::custom("NUL in response"));
                }
                Ok(Unique(v.into()))
            }
            fn visit_seq<S: SeqAccess<'de>>(
                self,
                mut seq: S,
            ) -> std::result::Result<Unique, S::Error> {
                let mut items = Vec::new();
                while let Some(Unique(item)) = seq.next_element()? {
                    items.push(item);
                }
                Ok(Unique(Value::Array(items)))
            }
            fn visit_map<M: MapAccess<'de>>(
                self,
                mut map: M,
            ) -> std::result::Result<Unique, M::Error> {
                let mut object = Map::new();
                while let Some(key) = map.next_key::<String>()? {
                    if key.contains('\0') || object.contains_key(&key) {
                        return Err(de::Error::custom("Invalid or duplicate object key"));
                    }
                    object.insert(key, map.next_value::<Unique>()?.0);
                }
                Ok(Unique(Value::Object(object)))
            }
        }
        de.deserialize_any(Node)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    const DEFAULT: Duration = Duration::from_secs(10);

    fn peer(fault: &str, deadline: Duration) -> Worker {
        let mut cmd = Command::new("python3");
        cmd.current_dir(resource_root().unwrap())
            .args(["-I", "-u", "tests/worker_peer.py", fault]);
        Worker::launch(cmd, deadline).unwrap()
    }

    fn sample() -> Definition {
        Definition::parse("define bump(x : ℝ) = x + 1").unwrap()
    }

    fn expect_failure(worker: &mut Worker, code: &str) {
        assert_eq!(worker.verify(&sample()).unwrap_err().code, code);
        assert!(worker.process.is_none());
        assert_eq!(worker.verify(&sample()).unwrap_err().code, "closed");
    }

    #[test]
    fn rejects_bad_frames_and_replaces_the_session() {
        for (fault, expected) in [
            ("capabilities", "version_mismatch"),
            ("malformed", "transport"),
            ("truncated", "invalid_frame"),
            ("truncated_json", "transport"),
            ("duplicate", "transport"),
            ("duplicate_nested", "transport"),
            ("unknown", "invalid_result"),
            ("nan", "transport"),
            ("invalid_unicode", "transport"),
            ("stale", "invalid_envelope"),
            ("version", "invalid_envelope"),
            ("incomplete", "invalid_result"),
            ("died", "disconnected"),
            ("oversize", "invalid_frame"),
        ] {
            expect_failure(&mut peer(fault, DEFAULT), expected);
            let mut fresh = peer("replay", DEFAULT);
            let reply = fresh.verify(&sample()).unwrap();
            assert_eq!(reply.result["status"], "rejected");
            assert_eq!(reply.result["diagnostics"][0]["message"], "bump");
        }
    }

    #[test]
    fn cancellation_and_timeout_close_the_process() {
        assert!(Worker::start(Duration::ZERO).is_err());
        assert!(Worker::start(Duration::from_secs(3601)).is_err());
        let start = Instant::now();
        expect_failure(&mut peer("hang", Duration::from_millis(200)), "timeout");
        let mut blocked = peer("hang", DEFAULT);
        let cancel = blocked.cancellation();
        let abort = thread::spawn(move || {
            thread::sleep(Duration::from_millis(200));
            cancel.cancel();
        });
        expect_failure(&mut blocked, "cancelled");
        abort.join().unwrap();
        assert!(start.elapsed() < DEFAULT);
        let mut fresh = peer("replay", DEFAULT);
        blocked.cancellation().cancel();
        assert_eq!(
            fresh.verify(&sample()).unwrap().result["status"],
            "rejected"
        );
    }

    #[test]
    fn survives_one_hundred_fresh_process_restarts() {
        let mut ids = HashSet::new();
        // One initial session followed by 100 process replacements. Each
        // peer replays its complete first reply on a different second request.
        for i in 0..=100 {
            let mut worker = peer("replay", DEFAULT);
            let name = format!("revision{i}");
            let source = format!("define {name}(x : ℝ) = x + 1");
            let reply = worker.verify(&Definition::parse(&source).unwrap()).unwrap();
            assert_eq!(reply.result["status"], "rejected");
            assert_eq!(reply.result["diagnostics"][0]["message"], name);
            assert!(ids.insert(reply.request["id"].as_u64().unwrap()));
            expect_failure(&mut worker, "invalid_envelope");
        }
        assert_eq!(ids.len(), 101);
    }
}
