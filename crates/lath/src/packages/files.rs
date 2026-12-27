//! Enumerate every package occurrence beneath held directory handles. The
//! contents of a lock are never used to select a file, tool or dependency.

use super::error;
use crate::module_files::linux::{self, directory_handle, Stamp};
use crate::settings::{self, sha256, Configuration};
use crate::Error;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

const MAX_ENTRIES: usize = 16384;
const MAX_PACKAGES: usize = 128;
const MAX_DEPTH: usize = 48;
const MAX_CONTENT: usize = 128 * 1024 * 1024;

fn unsafe_path(path: &str) -> Error {
    error("package.unsafe_path", path)
}

fn limit(path: &str) -> Error {
    error("package.limit", path)
}

pub(super) fn join(base: &str, path: &str) -> String {
    if base.is_empty() {
        path.to_owned()
    } else {
        format!("{base}/{path}")
    }
}

fn identity(dir: &File) -> Result<(u64, u64), Error> {
    let info = dir.metadata().map_err(|_| unsafe_path("directory"))?;
    Ok((info.dev(), info.ino()))
}

pub(super) struct Root {
    pub path: PathBuf,
    pub directory: File,
}

impl Root {
    pub fn open(path: &Path) -> Result<Self, Error> {
        let path = settings::host_path(path).map_err(|_| unsafe_path("root"))?;
        let directory = linux::directory(&path)?;
        Ok(Self { path, directory })
    }

    pub fn check(&self) -> Result<(), Error> {
        if identity(&linux::directory(&self.path)?)? != identity(&self.directory)? {
            return Err(error("package.changed", "root"));
        }
        Ok(())
    }

    pub fn capture(&self, initial: Option<&[u8]>) -> Result<Capture, Error> {
        let mut walk = Walk::default();
        walk.member(&self.directory, "", initial, None, 0)?;
        self.check()?;
        Ok(walk.result)
    }

    pub fn recheck(&self, initial: Option<&[u8]>, prior: &Capture) -> Result<(), Error> {
        match self.capture(initial) {
            Ok(now) if now == *prior => Ok(()),
            _ => Err(error("package.changed", "project inputs")),
        }
    }

    // Reopen the published project as an ordinary reader would. Only the
    // metadata installed by this transaction can acquire new file identities.
    pub fn published(&self, prior: &Capture, lock: &[u8], initialized: bool) -> Result<(), Error> {
        let mut now = self.capture(None)?;
        let root = now.members.get_mut("").unwrap();
        if root.lock.as_deref() != Some(lock) || now.content != prior.projected(lock.len())? {
            return Err(error("package.changed", "published lock"));
        }
        root.lock.clone_from(&prior.members[""].lock);
        now.files.remove("lath.lock");
        if initialized {
            now.files.remove("lath.toml");
        }
        if now.members != prior.members
            || now.directories != prior.directories
            || !now.files.iter().eq(prior
                .files
                .iter()
                .filter(|(name, _)| name.as_str() != "lath.lock"))
        {
            return Err(error("package.changed", "published inputs"));
        }
        Ok(())
    }
}

#[derive(PartialEq, Eq)]
pub(super) struct Member {
    pub config: Configuration,
    pub lock: Option<Vec<u8>>,
    pub files: BTreeMap<String, String>,
    pub sources: BTreeMap<String, String>,
}

impl Member {
    pub fn name(&self) -> &str {
        &self.config.settings.package.as_ref().unwrap().name
    }
}

#[derive(Default, PartialEq, Eq)]
pub(super) struct Capture {
    // Keys are root-relative, with the empty key reserved for the root.
    pub members: BTreeMap<String, Member>,
    pub bibliography: Option<Vec<u8>>,
    pub cases: BTreeMap<String, Vec<u8>>,
    // Transient race controls, deliberately excluded from all digests.
    directories: BTreeMap<String, (u64, u64)>,
    files: BTreeMap<String, Stamp>,
    pub(super) content: usize,
}

impl Capture {
    pub(super) fn stamp(&self, unit: &str) -> Option<&Stamp> {
        self.files.get(unit)
    }

    // The only permitted change to a captured project during proof repair
    // is one root manuscript. Apply the ordinary acquisition limits first.
    pub(super) fn edited_size(&self, unit: &str, next: usize) -> Result<usize, Error> {
        let before = self.members[""]
            .sources
            .get(unit)
            .ok_or_else(|| unsafe_path(unit))?
            .len();
        self.resized(unit, before, next)
    }

    pub(super) fn resized(&self, unit: &str, before: usize, next: usize) -> Result<usize, Error> {
        let sources: usize = self
            .members
            .values()
            .flat_map(|m| m.sources.values())
            .map(String::len)
            .sum();
        let content = self.content - before + next;
        if sources - before + next > linux::TOTAL_LIMIT || content > MAX_CONTENT {
            return Err(limit(unit));
        }
        Ok(content)
    }

    pub(super) fn edited(&mut self, unit: &str, source: &str, stamp: Stamp) -> Result<(), Error> {
        self.content = self.edited_size(unit, source.len())?;
        let root = self.members.get_mut("").unwrap();
        root.sources.insert(unit.to_owned(), source.to_owned());
        root.files
            .insert(unit.to_owned(), sha256(source.as_bytes()));
        self.files.insert(unit.to_owned(), stamp);
        Ok(())
    }

    pub fn projected(&self, lock_size: usize) -> Result<usize, Error> {
        let current = self.members[""].lock.as_ref().map_or(0, Vec::len);
        self.content
            .checked_sub(current)
            .and_then(|n| n.checked_add(lock_size))
            .filter(|&n| n <= MAX_CONTENT)
            .ok_or_else(|| limit("lath.lock"))
    }

    // The full recheck visits the lock before the rest of the tree. Compare
    // it again immediately before replacing an existing name.
    pub fn check_lock(&self, path: &Path) -> Result<(), Error> {
        let (stamp, bytes) = linux::read_bytes(path, "lath.lock")?;
        if self.files.get("lath.lock") != Some(&stamp)
            || self.members[""].lock.as_ref() != Some(&bytes)
        {
            return Err(error("package.changed", "lath.lock"));
        }
        Ok(())
    }
}

#[derive(Default)]
struct Walk {
    result: Capture,
    active: BTreeSet<String>,
    directories: BTreeSet<(u64, u64)>,
    entries: usize,
    source_bytes: usize,
}

impl Walk {
    fn read(&mut self, path: &Path, key: &str) -> Result<Vec<u8>, Error> {
        let (stamp, bytes) = linux::read_bytes(path, key)?;
        self.result.content += bytes.len();
        if self.result.content > MAX_CONTENT {
            return Err(limit(key));
        }
        self.result.files.insert(key.to_owned(), stamp);
        Ok(bytes)
    }

    fn member(
        &mut self,
        dir: &File,
        base: &str,
        initial: Option<&[u8]>,
        expected: Option<(&str, &str)>,
        depth: usize,
    ) -> Result<(), Error> {
        if self.result.members.len() + self.active.len() >= MAX_PACKAGES {
            return Err(limit(base));
        }
        let here = directory_handle(dir);
        let manifest = here.join("lath.toml");
        let lock_path = here.join("lath.lock");
        let present = settings::inspect(&manifest)?.is_some();
        let locked = settings::inspect(&lock_path)?.is_some();
        let bytes = match initial {
            Some(_) if present || locked => {
                return Err(error("project.exists", "lath.toml or lath.lock"))
            }
            Some(data) => {
                self.result.content += data.len();
                data.to_vec()
            }
            None if !present => return Err(error("package.manifest", base)),
            None => self.read(&manifest, &join(base, "lath.toml"))?,
        };
        let mut config = settings::configure(here, Some(&bytes), None).map_err(|e| {
            error(
                "package.manifest",
                &format!("{base}/lath.toml: {}", e.message),
            )
        })?;
        config.root = PathBuf::from(base);
        if config.settings.dependencies.len() >= MAX_PACKAGES {
            return Err(limit(base));
        }
        for path in config
            .settings
            .test_cases
            .iter()
            .flatten()
            .chain(config.settings.bibliography.iter())
        {
            let path = Path::new(path);
            if (base.is_empty() && path.starts_with(".git"))
                || path.starts_with("lath.toml")
                || path.starts_with("lath.lock")
                || config
                    .settings
                    .dependencies
                    .values()
                    .any(|dep| path.starts_with(&dep.path))
            {
                return Err(unsafe_path(path.to_str().unwrap()));
            }
        }
        let package = config.settings.package.as_ref().unwrap();
        if let Some((name, version)) = expected {
            if name != package.name || version != package.version {
                return Err(error("package.conflict", base));
            }
        }
        if !self.active.insert(package.name.clone()) {
            return Err(error("package.cycle", &package.name));
        }
        let lock = locked
            .then(|| self.read(&lock_path, &join(base, "lath.lock")))
            .transpose()?;
        let mut member = Member {
            config,
            lock,
            files: BTreeMap::new(),
            sources: BTreeMap::new(),
        };
        if !base.is_empty() {
            if let Some(lock) = &member.lock {
                member.files.insert("lath.lock".to_owned(), sha256(lock));
            }
        }
        self.visit(dir, base, &mut member, "", depth)?;
        if !member.sources.is_empty() {
            linux::paths(&member.sources.keys().cloned().collect::<Vec<_>>())?;
        }
        let mut paths = BTreeSet::new();
        for dep in member.config.settings.dependencies.values() {
            if !paths.insert(&dep.path)
                || Path::new(&dep.path).ancestors().skip(1).any(|parent| {
                    !parent.as_os_str().is_empty()
                        && self
                            .result
                            .members
                            .contains_key(&join(base, parent.to_str().unwrap()))
                })
                || !self.result.members.contains_key(&join(base, &dep.path))
            {
                return Err(unsafe_path(&dep.path));
            }
        }
        self.active.remove(member.name());
        self.result.members.insert(base.to_owned(), member);
        Ok(())
    }

    fn visit(
        &mut self,
        directory: &File,
        base: &str,
        member: &mut Member,
        relative: &str,
        depth: usize,
    ) -> Result<(), Error> {
        let key = join(base, relative);
        let id = identity(directory)?;
        if depth > MAX_DEPTH || !self.directories.insert(id) {
            return Err(unsafe_path(&key));
        }
        self.result.directories.insert(key, id);
        let here = directory_handle(directory);
        let mut names = BTreeMap::new();
        for entry in fs::read_dir(&here).map_err(|_| unsafe_path(relative))? {
            self.entries += 1;
            if self.entries > MAX_ENTRIES {
                return Err(limit(relative));
            }
            let name = entry
                .map_err(|_| unsafe_path(relative))?
                .file_name()
                .into_string()
                .map_err(|_| unsafe_path(relative))?;
            let folded = name.to_ascii_lowercase();
            if name.contains(['\\', ':'])
                || name.chars().any(char::is_control)
                || (matches!(folded.as_str(), "lath.toml" | "lath.lock") && folded != name)
                || names.insert(folded, name).is_some()
            {
                return Err(unsafe_path(relative));
            }
        }
        for name in names.values() {
            let local = join(relative, name);
            let key = join(base, &local);
            if key.len() > 4096 {
                return Err(limit(&key));
            }
            if matches!(name.as_str(), "lath.toml" | "lath.lock") {
                if !relative.is_empty() {
                    return Err(unsafe_path(&key));
                }
                continue;
            }
            let path = here.join(name);
            let meta = settings::inspect(&path)
                .map_err(|_| unsafe_path(&key))?
                .ok_or_else(|| error("package.changed", &key))?;
            if meta.is_dir() {
                let child = linux::open(&path, true, &key)?;
                if key == ".git" {
                    continue;
                }
                let dependencies = &member.config.settings.dependencies;
                if let Some((name, dep)) = dependencies.iter().find(|(_, dep)| dep.path == local) {
                    self.member(&child, &key, None, Some((name, &dep.version)), depth + 1)?;
                } else {
                    self.visit(&child, base, member, &local, depth + 1)?;
                }
                continue;
            }
            if !meta.is_file() || meta.nlink() != 1 {
                return Err(unsafe_path(&key));
            }
            let manuscript = name.ends_with(".lath");
            let options = &member.config.settings;
            if base.is_empty()
                && !manuscript
                && options.bibliography.as_ref() != Some(&local)
                && !options
                    .test_cases
                    .as_ref()
                    .is_some_and(|cases| cases.contains(&local))
            {
                continue;
            }
            let bytes = self.read(&path, &key)?;
            member.files.insert(local.clone(), sha256(&bytes));
            if manuscript {
                self.source_bytes += bytes.len();
                if self.source_bytes > linux::TOTAL_LIMIT {
                    return Err(limit(&key));
                }
                let source = String::from_utf8(bytes).map_err(|e| {
                    Error::new(
                        e.utf8_error().valid_up_to(),
                        format!("module.encoding: {key}"),
                    )
                })?;
                member.sources.insert(local, source);
            } else if base.is_empty() && options.bibliography.as_ref() == Some(&local) {
                self.result.bibliography = Some(bytes);
            } else if base.is_empty() {
                self.result.cases.insert(local, bytes);
            }
        }
        Ok(())
    }
}
