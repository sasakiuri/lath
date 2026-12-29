//! The provisioned Linux toolchain. No discovery from project files and no
//! subprocesses. Compare the lock to the compiled policy before hashing the
//! live toolchain. A lock update cannot approve a different dependency.
use crate::{settings::sha256, Error};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::env;
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::Read;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

const IMPORTS: &str = include_str!("../package-imports.sha256");
const MANIFEST: &[u8] = include_bytes!("../../../lake-manifest.json");

fn installation() -> Result<PathBuf, Error> {
    crate::worker::resource_root().map_err(|_| invalid("compiler installation"))
}

fn invalid(item: &str) -> Error {
    Error::new(
        0,
        format!("package.environment: unavailable or changed {item}"),
    )
}

// Reject devices and bound reads, even if the file is replaced while open.
// Preserve the identity of a hard-linked provisioned artifact across the
// check. The inode never enters the lock.
fn stamp(meta: &Metadata) -> (u64, u64, u64, i64, i64) {
    (
        meta.dev(),
        meta.ino(),
        meta.len(),
        meta.ctime(),
        meta.ctime_nsec(),
    )
}

fn digest(mut file: File, name: &str) -> Result<String, Error> {
    let mut hash = Sha256::new();
    let mut buf = [0_u8; 64 * 1024];
    let mut left = 256 * 1024 * 1024_usize;
    loop {
        let count = file.read(&mut buf).map_err(|_| invalid(name))?;
        if count == 0 {
            break;
        }
        left = left.checked_sub(count).ok_or_else(|| invalid(name))?;
        hash.update(&buf[..count]);
    }
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for byte in hash.finalize() {
        write!(hex, "{byte:02x}").expect("formatting a digest");
    }
    Ok(hex)
}

fn packages() -> Result<Vec<Value>, Error> {
    let lock: Value = serde_json::from_slice(MANIFEST).map_err(|_| invalid("Lake manifest"))?;
    lock["packages"]
        .as_array()
        .cloned()
        .ok_or_else(|| invalid("Lake packages"))
}

pub(crate) fn pins() -> Result<Value, Error> {
    if !cfg!(all(
        target_os = "linux",
        target_arch = "x86_64",
        target_env = "gnu"
    )) {
        return Err(invalid("platform"));
    }
    let manifest = packages()?;
    let mathlib = manifest
        .iter()
        .find(|p| p["name"] == "mathlib")
        .and_then(|p| p["rev"].as_str())
        .ok_or_else(|| invalid("Mathlib"))?;
    let compiler = File::open("/proc/self/exe").map_err(|_| invalid("compiler"))?;
    Ok(json!({
        "compiler":{"name":env!("CARGO_PKG_NAME"),"version":env!("CARGO_PKG_VERSION"),
                    "sha256":digest(compiler,"compiler")?},
        "adapter":{"version":2,
            "mainSha256":sha256(include_bytes!("../../../backends/lean/Main.lean")),
            "searchSha256":sha256(include_bytes!("../../../backends/lean/Search.lean"))},
        "protocol":{"version":2,"sha256":sha256(include_bytes!("../../../docs/protocol.md"))},
        "toolchain":{"lean":include_str!("../../../lean-toolchain").trim(),
            "leanSha256":sha256(include_bytes!("../../../lean-toolchain")),
            "rustSha256":sha256(include_bytes!("../../../rust-toolchain.toml"))},
        "mathlib":{"commit":mathlib,"manifestSha256":sha256(MANIFEST),
            "lakefileSha256":sha256(include_bytes!("../../../lakefile.toml"))},
        "imports":{"roots":["Lean","backends.lean.Search","Mathlib.Data.Real.Basic"],
            "count":IMPORTS.lines().filter(|s|s.ends_with(".olean")).count(),
            "sha256":sha256(IMPORTS.as_bytes())},
        "platform":"linux-x86_64-gnu",
        "policy":{"foundation":crate::settings::Settings::default().foundation,
            "additional":[],"trustLevel":0},
        "options":{"autoImplicit":false,"Elab.async":false,"closure":1},
        "paperTools":[]
    }))
}

// Match the first executable searched by the worker. Do not invoke a user
// wrapper, an installer or an arbitrary program to discover its sysroot.
fn lean_root(resources: &Path) -> Result<PathBuf, Error> {
    for key in ["LD_PRELOAD", "LD_AUDIT", "LEAN_SYSROOT", "LEAN_PATH"] {
        if env::var_os(key).is_some_and(|v| !v.is_empty()) {
            return Err(invalid(key));
        }
    }
    let dirs = if cfg!(all(feature = "distribution", not(test))) {
        vec![resources.join("bin")]
    } else {
        env::split_paths(&env::var_os("PATH").ok_or_else(|| invalid("PATH"))?).collect()
    };
    for dir in dirs {
        if !dir.is_absolute() {
            return Err(invalid("relative PATH"));
        }
        let candidate = dir.join("lean");
        match fs::metadata(&candidate) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Ok(m) if m.is_dir() || m.mode() & 0o111 == 0 => continue,
            Ok(m) if m.is_file() => (),
            _ => return Err(invalid("Lean executable")),
        }
        let path = fs::canonicalize(candidate).map_err(|_| invalid("Lean executable"))?;
        if !path.ends_with("bin/lean") {
            return Err(invalid("Lean executable"));
        }
        let root = path
            .ancestors()
            .nth(2)
            .ok_or_else(|| invalid("Lean sysroot"))?;
        if cfg!(all(feature = "distribution", not(test))) && root != resources {
            return Err(invalid("Lean sysroot"));
        }
        let mut dirs = vec![root.join("lib")];
        if let Some(value) = env::var_os("LD_LIBRARY_PATH") {
            dirs.extend(env::split_paths(&value));
        }
        for dir in dirs {
            for lib in [
                "libInit_shared.so",
                "libleanshared_1.so",
                "libleanshared.so",
            ] {
                absent(&dir.join(lib))?;
            }
        }
        return Ok(root.to_owned());
    }
    Err(invalid("Lean executable"))
}

fn absent(path: &Path) -> Result<(), Error> {
    if path.is_absolute()
        && matches!(fs::symlink_metadata(path), Err(e) if e.kind() == std::io::ErrorKind::NotFound)
    {
        Ok(())
    } else {
        Err(invalid("shadowed toolchain import"))
    }
}

fn check(path: &Path, expected: &str, name: &str) -> Result<Metadata, Error> {
    let bad = || invalid(name);
    let meta = fs::symlink_metadata(path).map_err(|_| bad())?;
    if !meta.is_file()
        || meta.len() > 256 * 1024 * 1024
        || fs::canonicalize(path).map_err(|_| bad())? != path
    {
        return Err(bad());
    }
    // O_NONBLOCK | O_NOFOLLOW on the pinned Linux profile.
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(0o4000 | 0o400000)
        .open(path)
        .map_err(|_| bad())?;
    if stamp(&meta) != stamp(&file.metadata().map_err(|_| bad())?)
        || digest(file, name)? != expected
    {
        return Err(bad());
    }
    Ok(meta)
}

// Lean selects the first search directory having the *root* component of
// an import. An earlier empty directory or root .olean can redirect or
// disable resolution even when every expected object remains intact.
fn check_search(
    root: &Path,
    lean: &Path,
    owners: &BTreeSet<(PathBuf, String)>,
) -> Result<(), Error> {
    let mut dirs = Vec::new();
    for pkg in packages()?.iter().rev() {
        let name = pkg["name"]
            .as_str()
            .ok_or_else(|| invalid("package name"))?;
        dirs.push(root.join(format!(".lake/packages/{name}/.lake/build/lib/lean")));
    }
    dirs.extend([root.join(".lake/build/lib/lean"), lean.join("lib/lean")]);
    for (owner, name) in owners {
        if !dirs.contains(owner) {
            return Err(invalid("module owner"));
        }
        for dir in dirs.iter().take_while(|p| *p != owner) {
            absent(&dir.join(name))?;
            absent(&dir.join(name).with_extension("olean"))?;
        }
    }
    Ok(())
}

pub(crate) fn validate() -> Result<(), Error> {
    Attestation::capture().map(drop)
}

// Bind one resident worker to every file whose contents passed the same
// validation as a clean package build. Check the negative search slots too.
#[derive(Clone)]
pub(crate) struct Attestation {
    root: PathBuf,
    lean: PathBuf,
    search: [Option<std::ffi::OsString>; 2],
    owners: BTreeSet<(PathBuf, String)>,
    entries: Vec<(PathBuf, Metadata, &'static str)>,
}

impl Attestation {
    pub(crate) fn executable(&self) -> PathBuf {
        self.lean.join("bin/lean")
    }

    fn search() -> [Option<std::ffi::OsString>; 2] {
        ["PATH", "LD_LIBRARY_PATH"].map(env::var_os)
    }

    pub(crate) fn search_digest(&self) -> String {
        use std::os::unix::ffi::OsStrExt;
        let paths = self
            .search
            .each_ref()
            .map(|v| v.as_ref().map(|s| sha256(s.as_bytes())));
        sha256(&serde_json::to_vec(&paths).expect("search digests"))
    }

    pub(crate) fn capture() -> Result<Self, Error> {
        let search = Self::search();
        let root = installation()?;
        let lean = lean_root(&root)?;
        let mut entries = Vec::new();
        let mut owners = BTreeSet::new();
        for (name, bytes) in [
            ("lake-manifest.json", MANIFEST),
            ("lakefile.toml", include_bytes!("../../../lakefile.toml")),
            ("lean-toolchain", include_bytes!("../../../lean-toolchain")),
            (
                "rust-toolchain.toml",
                include_bytes!("../../../rust-toolchain.toml"),
            ),
            (
                "backends/lean/Main.lean",
                include_bytes!("../../../backends/lean/Main.lean"),
            ),
            (
                "backends/lean/Search.lean",
                include_bytes!("../../../backends/lean/Search.lean"),
            ),
            (
                "docs/protocol.md",
                include_bytes!("../../../docs/protocol.md"),
            ),
            ("crates/lath/package-imports.sha256", IMPORTS.as_bytes()),
        ] {
            let path = root.join(name);
            let meta = check(&path, &sha256(bytes), name)?;
            entries.push((path, meta, name));
        }
        for line in IMPORTS.lines() {
            let (expected, name) = line
                .split_once("  ")
                .ok_or_else(|| invalid("import list"))?;
            let base = if name.starts_with(".lake/") {
                &root
            } else {
                &lean
            };
            let path = base.join(name);
            if let Some(module) = name.strip_suffix(".olean") {
                let (dir, tail) = module
                    .split_once("lib/lean/")
                    .ok_or_else(|| invalid("import path"))?;
                let package = tail
                    .split('/')
                    .next()
                    .ok_or_else(|| invalid("import path"))?;
                owners.insert((base.join(dir).join("lib/lean"), package.to_owned()));
            }
            let meta = check(&path, expected, name)?;
            entries.push((path, meta, name));
        }
        let guard = Self {
            root,
            lean,
            search,
            owners,
            entries,
        };
        guard.check()?;
        Ok(guard)
    }

    /// Extend a captured environment with a compiler-owned input. An
    /// additional service can narrow its pins without changing project locks.
    pub(crate) fn include(&mut self, name: &'static str, expected: &str) -> Result<(), Error> {
        let path = self.root.join(name);
        let meta = check(&path, expected, name)?;
        self.entries.push((path, meta, name));
        Ok(())
    }

    pub(crate) fn check(&self) -> Result<(), Error> {
        if Self::search() != self.search || installation()? != self.root {
            return Err(invalid("search path"));
        }
        check_search(&self.root, &self.lean, &self.owners)?;
        for (path, meta, name) in &self.entries {
            if stamp(meta) != stamp(&fs::symlink_metadata(path).map_err(|_| invalid(name))?) {
                return Err(invalid(name));
            }
        }
        if lean_root(&self.root)? != self.lean {
            return Err(invalid("Lean executable"));
        }
        Ok(())
    }
}
