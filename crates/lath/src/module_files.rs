//! Acquire a bounded, read-only snapshot of one explicit project. The file
//! inventory is caller-supplied. No directory discovery or automatic imports.

use crate::Error;
use std::collections::BTreeMap;
use std::path::Path;

/// Exact manifest SHA-256 and project-relative source texts.
type Snapshot = (String, BTreeMap<String, String>);

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn read(_: &Path, _: &[String]) -> Result<Snapshot, Error> {
    Err(Error::new(
        0,
        "module.platform: unsupported filesystem checks",
    ))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) use linux::read;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) mod linux {
    use super::*;
    use crate::{parser, settings};
    use std::collections::BTreeSet;
    use std::fs::{File, Metadata, OpenOptions};
    use std::io::Read;
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    use std::path::PathBuf;

    pub(crate) const FILE_LIMIT: u64 = 4 * 1024 * 1024;
    pub(crate) const TOTAL_LIMIT: usize = 32 * 1024 * 1024;
    // Linux x86-64 fcntl.h. Always open one component beneath a held directory.
    // O_NONBLOCK also prevents a swapped FIFO from blocking the opener.
    const O_NONBLOCK: i32 = 0o4000;
    const O_DIRECTORY: i32 = 0o200000;
    const O_NOFOLLOW: i32 = 0o400000;
    const O_PATH: i32 = 0o10000000;

    fn error(code: &str, name: &str) -> Error {
        Error::new(0, format!("module.{code}: {name:?}"))
    }

    pub(crate) fn paths(files: &[String]) -> Result<Vec<&str>, Error> {
        if files.is_empty() {
            return Err(error("empty", "no files"));
        }
        if files.len() > 4096 {
            return Err(error("limit", "too many files"));
        }
        let mut sorted: Vec<_> = files.iter().map(String::as_str).collect();
        sorted.sort_unstable();
        let mut seen = BTreeSet::new();
        for &file in &sorted {
            if file.len() > 4096 {
                return Err(error("limit", "path too long"));
            }
            // Check the spelling before Path can normalize repeated separators.
            if !file
                .strip_suffix(".lath")
                .is_some_and(|s| s.split('/').all(parser::is_name))
            {
                return Err(error("unsafe_path", file));
            }
            if !seen.insert(file.to_ascii_lowercase()) {
                return Err(error("duplicate_file", file));
            }
        }
        Ok(sorted)
    }

    pub(crate) fn open(path: &Path, directory: bool, name: &str) -> Result<File, Error> {
        // Traversal requires search permission, not a directory listing.
        let flags = O_NOFOLLOW
            | if directory {
                O_DIRECTORY | O_PATH
            } else {
                O_NONBLOCK
            };
        OpenOptions::new()
            .read(true)
            .custom_flags(flags)
            .open(path)
            .map_err(|_| error("unsafe_path", name))
    }

    pub(crate) fn directory_handle(directory: &File) -> PathBuf {
        PathBuf::from(format!("/proc/self/fd/{}", directory.as_raw_fd()))
    }

    // These stat fields are transient race controls. Do not include them or the
    // absolute host path in the relocatable project fingerprint.
    #[derive(Debug, Eq, PartialEq)]
    pub(crate) struct Stamp {
        device: u64,
        inode: u64,
        bytes: u64,
        changed: (i64, i64),
    }

    fn stamp(meta: Metadata, name: &str) -> Result<Stamp, Error> {
        if !meta.is_file() || meta.nlink() != 1 {
            return Err(error("unsafe_path", name));
        }
        if meta.len() > FILE_LIMIT {
            return Err(error("limit", name));
        }
        Ok(Stamp {
            device: meta.dev(),
            inode: meta.ino(),
            bytes: meta.len(),
            changed: (meta.ctime(), meta.ctime_nsec()),
        })
    }

    pub(crate) fn read_bytes(path: &Path, name: &str) -> Result<(Stamp, Vec<u8>), Error> {
        let info = settings::inspect(path)
            .map_err(|_| error("unsafe_path", name))?
            .ok_or_else(|| error("missing_file", name))?;
        let expected = stamp(info, name)?;
        let file = open(path, false, name)?;
        let observed = || stamp(file.metadata().map_err(|_| error("changed", name))?, name);
        if expected != observed()? {
            return Err(error("changed", name));
        }
        let mut data = Vec::new();
        (&file)
            .take(FILE_LIMIT + 1)
            .read_to_end(&mut data)
            .map_err(|_| error("changed", name))?;
        if expected != observed()? || data.len() as u64 != expected.bytes {
            return Err(error("changed", name));
        }
        Ok((expected, data))
    }

    pub(crate) fn load(root: &File, name: &str) -> Result<(Stamp, String), Error> {
        let (missing, encoding) = if name == "lath.toml" {
            ("project", "project")
        } else {
            ("missing_file", "encoding")
        };
        let mut parent = root.try_clone().map_err(|_| error("unsafe_path", name))?;
        let mut parts = name.split('/').peekable();
        while let Some(part) = parts.next() {
            let path = directory_handle(&parent).join(part);
            settings::inspect(&path)
                .map_err(|_| error("unsafe_path", name))?
                .ok_or_else(|| error(missing, name))?;
            if parts.peek().is_some() {
                parent = open(&path, true, name)?;
                for marker in ["lath.toml", "lath.lock"] {
                    let boundary = directory_handle(&parent).join(marker);
                    if settings::inspect(&boundary)
                        .map_err(|_| error("unsafe_path", name))?
                        .is_some()
                    {
                        return Err(error("project", name));
                    }
                }
                continue;
            }
            let (expected, data) = read_bytes(&path, name)?;
            let source = String::from_utf8(data).map_err(|e| {
                Error::new(
                    e.utf8_error().valid_up_to(),
                    format!("module.{encoding}: {name:?}"),
                )
            })?;
            return Ok((expected, source));
        }
        Err(error("unsafe_path", name))
    }

    pub(crate) fn directory(root: &Path) -> Result<File, Error> {
        let path = settings::host_path(root).map_err(|_| error("unsafe_path", "root"))?;
        // host_path returns an absolute spelling. Reopen each component with
        // O_NOFOLLOW in case an ancestor was replaced since validation.
        let mut dir = open(Path::new("/"), true, "root")?;
        for part in path.iter().skip(1) {
            dir = open(&directory_handle(&dir).join(part), true, "root")?;
        }
        Ok(dir)
    }

    fn project(root: &Path) -> Result<(File, (Stamp, String)), Error> {
        let dir = directory(root)?;
        let (manifest, source) = load(&dir, "lath.toml")?;
        settings::parse(&directory_handle(&dir), source.as_bytes())
            .map_err(|_| error("project", "lath.toml"))?;
        let lock = directory_handle(&dir).join("lath.lock");
        if let Some(meta) =
            settings::inspect(&lock).map_err(|_| error("unsafe_path", "lath.lock"))?
        {
            if !meta.is_file() || meta.nlink() != 1 {
                return Err(error("unsafe_path", "lath.lock"));
            }
        }
        Ok((dir, (manifest, source)))
    }

    pub(crate) fn read(root: &Path, files: &[String]) -> Result<Snapshot, Error> {
        let files = paths(files)?;
        let (directory, manifest) = project(root)?;
        let mut remaining = TOTAL_LIMIT;
        let mut first = Vec::with_capacity(files.len());
        let mut identities = BTreeSet::new();
        for name in files {
            let (id, data) = load(&directory, name)?;
            if !identities.insert((id.device, id.inode)) {
                return Err(error("duplicate_file", name));
            }
            remaining = remaining
                .checked_sub(data.len())
                .ok_or_else(|| error("limit", name))?;
            first.push((name, id, data));
        }
        // Check again through the caller's path, including the root and every
        // project boundary. Nothing is published if any input changed.
        let (current, revision) = project(root).map_err(|_| error("changed", "root"))?;
        if revision != manifest {
            return Err(error("changed", "lath.toml"));
        }
        let mut result = BTreeMap::new();
        for (name, id, data) in first {
            let (now, source) = load(&current, name).map_err(|_| error("changed", name))?;
            if id != now || data != source {
                return Err(error("changed", name));
            }
            result.insert(name.to_owned(), data);
        }
        Ok((settings::sha256(manifest.1.as_bytes()), result))
    }

    #[test]
    fn source_revision_distinguishes_equal_bytes_and_pins_the_root() {
        use std::{fs, os::unix::fs::symlink};

        let base = std::env::temp_dir().join(format!("lath-pin-{}", std::process::id()));
        fs::create_dir(&base).unwrap();
        let root = base.join("Project");
        fs::create_dir(&root).unwrap();
        fs::write(
            root.join("lath.toml"),
            "schema=1\n[package]\nname=\"Study\"\nversion=\"1.0.0\"\n",
        )
        .unwrap();
        let source = "define one : ℕ = 1\r\n";
        let name = "Unit.lath";
        fs::write(root.join(name), source).unwrap();
        let (hash, units) = read(&root, &[name.into()]).unwrap();
        assert_eq!(
            hash,
            settings::sha256(&fs::read(root.join("lath.toml")).unwrap())
        );
        assert_eq!(units[name], source);

        let (dir, _) = project(&root).unwrap();
        let before = load(&dir, name).unwrap();
        fs::write(root.join("Other.lath"), source).unwrap();
        fs::rename(root.join("Other.lath"), root.join(name)).unwrap();
        let after = load(&dir, name).unwrap();
        assert_eq!(before.1, after.1);
        assert_ne!(before.0, after.0);

        fs::rename(&root, base.join("Moved")).unwrap();
        fs::write(base.join(name), "different").unwrap();
        symlink(&base, &root).unwrap();
        assert_eq!(load(&dir, name).unwrap(), after);
        assert!(project(&root).is_err());
        fs::remove_dir_all(base).unwrap();
    }
}
