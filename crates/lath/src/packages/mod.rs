//! Shared offline package service. All read and build entry points resolve
//! the same immutable inputs and link the same typed graph. Only explicit
//! initialization and relocking may publish metadata. No proof credit.

mod buffers;
mod files;
pub(crate) use buffers::Buffers;
mod input;
pub(crate) mod repair;
pub(crate) use input::project_input;
pub use input::{input, memory};
#[cfg(test)]
mod tests;
mod write;

use crate::module_files::linux;
use crate::modules::{self, Package};
use crate::settings::{self, sha256, Configuration};
use crate::{package_environment, Error};
use files::{join, Capture, Member, Root};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn error(code: &str, item: &str) -> Error {
    Error::new(0, format!("{code}: {item}"))
}

fn mismatch(base: &str) -> Error {
    error("package.lock_mismatch", &join(base, "lath.lock"))
}

fn digest(value: &Value) -> String {
    sha256(&serde_json::to_vec(value).unwrap())
}

struct Lock {
    data: Value,
    bytes: Vec<u8>,
}

impl Member {
    fn manifest(&self) -> Value {
        let config = &self.config;
        let settings = &config.settings;
        let package = settings.package.as_ref().unwrap();
        let edges = settings
            .dependencies
            .iter()
            .map(|(name, dep)| json!({"name":name,"path":dep.path,"version":dep.version}))
            .collect::<Vec<_>>();
        json!({
            "name":package.name, "version":package.version,
            "manifestSha256":config.manifest_sha256,
            "settingsSha256":config.settings_sha256,
            "dependencies":edges
        })
    }
}

impl Capture {
    // A declared local dependency can itself be a locked project. Validate
    // each such lock in its own coordinate system. A diamond may use several
    // locations for one identity only when every pin agrees at every level.
    fn candidate(&self, base: &str, environment: &Value) -> Result<Lock, Error> {
        let prefix = join(base, "");
        let mut rows = BTreeMap::new();
        for (path, member) in &self.members {
            let Some(relative) = path.strip_prefix(&prefix).filter(|p| !p.is_empty()) else {
                continue;
            };
            let mut row = member.manifest();
            row["files"] = json!(member.files);
            let (expected, paths) = rows
                .entry(member.name())
                .or_insert_with(|| (row.clone(), Vec::new()));
            if *expected != row {
                return Err(error("package.conflict", member.name()));
            }
            paths.push(relative);
        }
        let packages = rows
            .into_values()
            .map(|(mut row, paths)| {
                row["paths"] = json!(paths);
                row
            })
            .collect::<Vec<_>>();
        let data = json!({"version":1,"root":self.members[base].manifest(),
            "packages":packages,"environment":environment});
        let mut bytes = serde_json::to_vec(&data).unwrap();
        bytes.push(b'\n');
        if bytes.len() as u64 > linux::FILE_LIMIT {
            return Err(error("package.limit", "lath.lock"));
        }
        Ok(Lock { data, bytes })
    }

    fn lock(&self, environment: &Value, refresh: bool) -> Result<Lock, Error> {
        let lock = self.candidate("", environment)?;
        if !refresh && self.members[""].lock.as_deref() != Some(&lock.bytes) {
            return Err(mismatch(""));
        }
        for (path, member) in &self.members {
            if !path.is_empty() {
                if let Some(bytes) = &member.lock {
                    if *bytes != self.candidate(path, environment)?.bytes {
                        return Err(mismatch(path));
                    }
                }
            }
        }
        Ok(lock)
    }

    fn link(
        &self,
        config: &Configuration,
        lock: Lock,
        environment: &Value,
    ) -> Result<Value, Error> {
        self.link_with(config, lock, environment, None)
    }

    fn packages<'a>(&'a self, root_sources: &'a BTreeMap<String, String>) -> Vec<Package<'a>> {
        let mut seen = BTreeSet::new();
        let mut packages = Vec::new();
        for (path, member) in &self.members {
            if seen.insert(member.name()) {
                packages.push(Package {
                    path,
                    sources: if path.is_empty() {
                        root_sources
                    } else {
                        &member.sources
                    },
                    settings: &member.config.settings,
                });
            }
        }
        packages
    }

    fn link_with(
        &self,
        config: &Configuration,
        lock: Lock,
        environment: &Value,
        retain: Option<&mut modules::Linked>,
    ) -> Result<Value, Error> {
        let packages = self.packages(&self.members[""].sources);
        let mut revisions = BTreeMap::new();
        for (path, member) in &self.members {
            for local in member.sources.keys() {
                revisions.insert(join(path, local), member.files[local].clone());
            }
        }
        report(
            config,
            Some(lock),
            environment,
            &packages,
            &revisions,
            &self.members[""].files,
            retain,
        )
    }
}

fn report(
    config: &Configuration,
    lock: Option<Lock>,
    environment: &Value,
    packages: &[Package<'_>],
    revisions: &BTreeMap<String, String>,
    inputs: &BTreeMap<String, String>,
    retain: Option<&mut modules::Linked>,
) -> Result<Value, Error> {
    let mut result = modules::link_retaining(packages, config.manifest_sha256.as_deref(), retain)?;
    result["proofState"] = json!("unchecked");
    result["artifacts"] = Value::Array(
        result["modules"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| json!({"module":row["name"],"sha256":digest(row)}))
            .collect(),
    );
    result["origin"] = json!(config.origin);
    result["settings"] = json!(config.settings);
    result["settingsSha256"] = json!(config.settings_sha256);
    result["lockSha256"] = json!(lock.as_ref().map(|l| sha256(&l.bytes)));
    result["lock"] = lock.map_or(Value::Null, |l| l.data);
    result["environmentSha256"] = json!(digest(environment));
    result["revisions"] = json!(revisions);
    result["inputs"] = json!(inputs);
    result["snapshot"] = json!(digest(&result));
    Ok(result)
}

fn project(
    path: &Path,
    discovery: Option<&Configuration>,
    initial: Option<&[u8]>,
    refresh: bool,
) -> Result<Value, Error> {
    project_with(
        path,
        discovery,
        initial,
        refresh,
        package_environment::validate,
    )
}

fn project_with(
    path: &Path,
    discovery: Option<&Configuration>,
    initial: Option<&[u8]>,
    refresh: bool,
    validate: impl FnOnce() -> Result<(), Error>,
) -> Result<Value, Error> {
    let root = Root::open(path)?;
    let directory = refresh.then(|| write::exclusive(&root)).transpose()?;
    let capture = root.capture(initial)?;
    let evaluate = || {
        let persisted = &capture.members[""].config;
        let config = discovery.unwrap_or(persisted);
        if config.manifest_sha256 != persisted.manifest_sha256 {
            return Err(error("package.changed", "lath.toml"));
        }
        let environment = package_environment::pins()?;
        let lock = capture.lock(&environment, refresh)?;
        validate()?;
        let bytes = lock.bytes.clone();
        let result = capture.link(config, lock, &environment)?;
        Ok((result, bytes))
    };
    let outcome = evaluate();
    // Failed linking and lock diagnostics belong to the captured inputs
    // too. A later edit takes priority over any result for the old bytes.
    if directory.is_none() {
        root.recheck(initial, &capture)?;
    }
    let (result, bytes) = outcome?;
    if let Some(directory) = &directory {
        write::publish(&root, directory, &capture, initial, &bytes)?;
    }
    Ok(result)
}

/// Create a version 0.1.0 package and lock in an existing directory. Never
/// overwrite either metadata file or introduce implicit dependencies.
pub fn init(path: &Path, name: Option<&str>) -> Result<Value, Error> {
    let name = name
        .or_else(|| path.file_name()?.to_str())
        .unwrap_or_default();
    settings::identifier(name).map_err(|_| error("package.manifest", "invalid package name"))?;
    let manifest = format!("schema = 1\n\n[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n");
    if manifest.len() as u64 > linux::FILE_LIMIT {
        return Err(error("package.limit", "lath.toml"));
    }
    let mut result = project(path, None, Some(manifest.as_bytes()), true)?;
    result["paths"] = json!(["lath.toml", "lath.lock"]);
    Ok(result)
}

/// Compile the local package graph in memory. A regular build never creates
/// or repairs a lock. The explicit refresh flag allows only a root lock write.
pub fn build(root: &Path, refresh: bool) -> Result<Value, Error> {
    project(root, None, None, refresh)
}

/// Resolve a project or a genuine standalone file for a read-only client.
/// A budget override affects the snapshot but cannot mutate the lock.
pub fn resolve(target: &Path, root: Option<&Path>, budget: Option<u16>) -> Result<Value, Error> {
    let config = settings::resolve(target, root, budget)?;
    let path = settings::host_path(target)?;
    let result = if config.manifest_sha256.is_some() {
        let result = project(&config.root, Some(&config), None, false)?;
        if path.is_file() {
            let local = path
                .strip_prefix(&config.root)
                .ok()
                .and_then(Path::to_str)
                .ok_or_else(|| error("package.changed", "target"))?;
            if result["revisions"].get(local).is_none() {
                return Err(error("package.unsafe_path", local));
            }
        }
        result
    } else {
        let name = path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| error("package.unsafe_path", "target"))?
            .to_owned();
        linux::paths(std::slice::from_ref(&name))?;
        let directory = Root::open(&config.root)?;
        let file = linux::directory_handle(&directory.directory).join(&name);
        let (id, bytes) = linux::read_bytes(&file, &name)?;
        let revisions = BTreeMap::from([(name.clone(), sha256(&bytes))]);
        let source = String::from_utf8(bytes)
            .map_err(|e| Error::new(e.utf8_error().valid_up_to(), "module.encoding: target"))?;
        let sources = BTreeMap::from([(name.clone(), source)]);
        let package = Package {
            path: "",
            sources: &sources,
            settings: &config.settings,
        };
        let environment = package_environment::pins()?;
        package_environment::validate()?;
        let result = report(
            &config,
            None,
            &environment,
            &[package],
            &revisions,
            &revisions,
            None,
        )?;
        let (now, bytes) = linux::read_bytes(&file, &name)?;
        if now != id || bytes != sources[&name].as_bytes() {
            return Err(error("package.changed", &name));
        }
        directory.check()?;
        result
    };
    if settings::resolve(target, root, budget)? != config {
        return Err(error("package.changed", "discovery"));
    }
    Ok(result)
}

/// Keep the linked MIR, exact sources and configured resource from the same
/// held snapshot. Recheck after the consumer finishes, including on failure.
pub(crate) fn with_manuscript<T>(
    path: &Path,
    consume: impl FnOnce(Value, modules::Linked, Option<&[u8]>, &Path) -> Result<T, Error>,
) -> Result<T, Error> {
    with_project(path, |receipt, views, book, executable, _| {
        consume(receipt, views, book, executable)
    })
}

// A reverse translation must resolve its reconstructed files under exactly
// the dependency graph and settings of the held project.
pub(crate) fn with_project<T>(
    path: &Path,
    consume: impl FnOnce(
        Value,
        modules::Linked,
        Option<&[u8]>,
        &Path,
        &[Package<'_>],
    ) -> Result<T, Error>,
) -> Result<T, Error> {
    with_resources(path, |receipt, views, book, executable, packages, _| {
        consume(receipt, views, book, executable, packages)
    })
}

/// Keep inert tests in the very same capture as manuscript bytes.
/// Never reopen a manifest-selected path to collect new expectations.
pub(crate) fn with_cases<T>(
    path: &Path,
    consume: impl FnOnce(Value, modules::Linked, &Path, &BTreeMap<String, Vec<u8>>) -> Result<T, Error>,
) -> Result<T, Error> {
    with_resources(path, |receipt, views, _, executable, _, cases| {
        consume(receipt, views, executable, cases)
    })
}

/// Keep the root handle, source graph and environment guard together for
/// clients that need to validate more than one response against a capture.
pub(crate) struct Project {
    root: Root,
    capture: Capture,
    guard: package_environment::Attestation,
}

impl Project {
    pub(crate) fn open(path: &Path) -> Result<Self, Error> {
        let root = Root::open(path)?;
        let capture = root.capture(None)?;
        let guard = package_environment::Attestation::capture()?;
        Ok(Self {
            root,
            capture,
            guard,
        })
    }

    pub(crate) fn resources(&self) -> (Option<&[u8]>, std::path::PathBuf) {
        (
            self.capture.bibliography.as_deref(),
            self.guard.executable(),
        )
    }

    pub(crate) fn root(&self) -> &Path {
        &self.root.path
    }

    pub(crate) fn input(&self) -> Result<Value, Error> {
        input::locked(&self.capture.members[""].config, &self.capture, None)
    }

    pub(crate) fn link(&self) -> Result<(Value, modules::Linked), Error> {
        let config = &self.capture.members[""].config;
        let environment = package_environment::pins()?;
        let lock = self.capture.lock(&environment, false)?;
        let mut views = modules::Linked::new();
        let graph = self
            .capture
            .link_with(config, lock, &environment, Some(&mut views))?;
        self.guard.check()?;
        Ok((graph, views))
    }

    pub(crate) fn check(&self) -> Result<(), Error> {
        self.root.recheck(None, &self.capture)?;
        self.guard.check()
    }
}

fn with_resources<T>(
    path: &Path,
    consume: impl FnOnce(
        Value,
        modules::Linked,
        Option<&[u8]>,
        &Path,
        &[Package<'_>],
        &BTreeMap<String, Vec<u8>>,
    ) -> Result<T, Error>,
) -> Result<T, Error> {
    let project = Project::open(path)?;
    let capture = &project.capture;
    let outcome = project.link().and_then(|(receipt, views)| {
        let (book, executable) = project.resources();
        consume(
            receipt,
            views,
            book,
            &executable,
            &capture.packages(&capture.members[""].sources),
            &capture.cases,
        )
    });
    project.check()?;
    outcome
}
