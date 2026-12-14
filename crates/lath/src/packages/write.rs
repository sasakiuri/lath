//! Metadata publication under the same cooperative directory lock as the
//! editor. All names below are single components under a pinned directory.

use super::error;
use super::files::{Capture, Root};
use crate::module_files::linux::{directory_handle, open, read_bytes};
use crate::Error;
use std::ffi::{c_char, c_int, c_uint, CString};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

fn failure(_: std::io::Error) -> Error {
    error("package.write", "cannot publish project metadata")
}

pub(super) fn exclusive(root: &Root) -> Result<File, Error> {
    let dir = File::open(directory_handle(&root.directory)).map_err(failure)?;
    dir.lock().map_err(failure)?;
    root.check()?;
    Ok(dir)
}

// Linux renameat2. Never emulate no-replace with a check followed by an
// overwriting rename, or an exchange with two individually visible renames.
const NOREPLACE: c_uint = 1;
const EXCHANGE: c_uint = 2;

pub(super) fn exchange(directory: &File, source: &Path, target: &Path) -> Result<(), Error> {
    rename(directory, source, target, EXCHANGE)
}

fn rename(directory: &File, source: &Path, target: &Path, flags: c_uint) -> Result<(), Error> {
    unsafe extern "C" {
        fn renameat2(
            old_fd: c_int,
            old: *const c_char,
            new_fd: c_int,
            new: *const c_char,
            flags: c_uint,
        ) -> c_int;
    }
    let component =
        |path: &Path| CString::new(path.file_name().unwrap().as_encoded_bytes()).unwrap();
    let old = component(source);
    let new = component(target);
    let fd = directory.as_raw_fd();
    // SAFETY: both names are live NUL-terminated strings and the directory
    // descriptor stays open for this synchronous call. No pointers escape.
    if unsafe { renameat2(fd, old.as_ptr(), fd, new.as_ptr(), flags) } != 0 {
        return Err(failure(std::io::Error::last_os_error()));
    }
    Ok(())
}

// A rename changes ctime. Retain the descriptor and exact bytes across
// publication to distinguish an unrelated file with identical contents.
struct Held<'a> {
    file: File,
    bytes: &'a [u8],
}

impl Held<'_> {
    fn owns(&self, path: &Path) -> bool {
        match (self.file.metadata(), fs::symlink_metadata(path)) {
            (Ok(a), Ok(b)) => a.dev() == b.dev() && a.ino() == b.ino(),
            _ => false,
        }
    }

    fn check(&self, path: &Path) -> Result<(), Error> {
        if !self.owns(path) {
            return Err(error("package.changed", "metadata identity"));
        }
        let (_, current) = read_bytes(path, "transaction metadata")?;
        if current != self.bytes || !self.owns(path) {
            return Err(error("package.changed", "transaction metadata"));
        }
        Ok(())
    }

    fn remove(&self, path: &Path) -> Result<(), Error> {
        self.check(path)?;
        fs::remove_file(path).map_err(failure)
    }
}

struct Staged<'a> {
    path: PathBuf,
    held: Held<'a>,
}

impl<'a> Staged<'a> {
    fn create(directory: &File, bytes: &'a [u8]) -> Result<Self, Error> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let suffix = NEXT.fetch_add(1, Ordering::Relaxed);
        let path =
            directory_handle(directory).join(format!(".lath-{}-{suffix}.tmp", std::process::id()));
        let file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
            .map_err(failure)?;
        let mut staged = Self {
            path,
            held: Held { file, bytes },
        };
        staged.held.file.write_all(bytes).map_err(failure)?;
        staged.held.file.sync_all().map_err(failure)?;
        Ok(staged)
    }
}

impl Drop for Staged<'_> {
    fn drop(&mut self) {
        // Never delete a displaced original or another writer's replacement.
        let _ = self.held.remove(&self.path);
    }
}

pub(super) fn publish(
    root: &Root,
    directory: &File,
    prior: &Capture,
    manifest: Option<&[u8]>,
    lock: &[u8],
) -> Result<(), Error> {
    publish_with_sync(root, directory, prior, manifest, lock, File::sync_all)
}

pub(super) fn publish_with_sync(
    root: &Root,
    directory: &File,
    prior: &Capture,
    manifest: Option<&[u8]>,
    lock: &[u8],
    mut sync: impl FnMut(&File) -> std::io::Result<()>,
) -> Result<(), Error> {
    prior.projected(lock.len())?;
    let previous = prior.members[""].lock.as_deref();
    if previous == Some(lock) {
        return root.recheck(manifest, prior);
    }
    let staged = Staged::create(directory, lock)?;
    let initial = manifest
        .map(|bytes| Staged::create(directory, bytes))
        .transpose()?;
    let target = directory_handle(directory).join("lath.lock");
    let marker = directory_handle(directory).join("lath.toml");
    root.recheck(manifest, prior)?;
    staged.held.check(&staged.path)?;
    let backup = if let Some(bytes) = previous {
        let held = Held {
            file: open(&target, false, "lath.lock")?,
            bytes,
        };
        held.check(&target)?;
        prior.check_lock(&target)?;
        exchange(directory, &staged.path, &target)?;
        Some(held)
    } else {
        rename(directory, &staged.path, &target, NOREPLACE)?;
        None
    };
    let mut installed = false;
    let result = (|| {
        if let Some(file) = &initial {
            // The lock must be durable before creating the commit marker.
            // An interrupted initialization with only a lock fails discovery.
            sync(directory).map_err(failure)?;
            root.check()?;
            staged.held.check(&target)?;
            file.held.check(&file.path)?;
            rename(directory, &file.path, &marker, NOREPLACE)?;
            installed = true;
        }
        sync(directory).map_err(failure)?;
        root.published(prior, lock, initial.is_some())?;
        staged.held.check(&target)?;
        if let Some(file) = &initial {
            file.held.check(&marker)?;
        }
        if let Some(old) = &backup {
            // This is the last fallible action. Publication itself is already
            // durable. A crash may leave a redundant copy of the old lock.
            old.remove(&staged.path)?;
        }
        Ok(())
    })();
    if let Err(err) = result {
        let rollback = (|| {
            if installed {
                initial.as_ref().unwrap().held.remove(&marker)?;
            }
            if let Some(old) = &backup {
                staged.held.check(&target)?;
                old.check(&staged.path)?;
                exchange(directory, &staged.path, &target)?;
                old.check(&target)?;
            } else {
                staged.held.remove(&target)?;
            }
            directory.sync_all().map_err(failure)
        })();
        if rollback.is_err() {
            let item = if backup.as_ref().is_some_and(|o| o.owns(&staged.path)) {
                format!(
                    "inspect retained lock {}",
                    staged.path.file_name().unwrap().to_string_lossy()
                )
            } else {
                "inspect project metadata and staged files".to_owned()
            };
            return Err(error("package.recovery", &item));
        }
        return Err(err);
    }
    Ok(())
}
