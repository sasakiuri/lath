//! Filesystem primitives for the Linux x86-64 proof writer.
use super::{conflict, error, failure, linux, unsafe_input, write, Error, Root};
use std::fs::{self, File, Metadata, OpenOptions, TryLockError};
use std::io::{self, Read};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

pub(super) fn lock(root: &Root) -> Result<File, Error> {
    let directory = File::open(linux::directory_handle(&root.directory)).map_err(failure)?;
    directory.try_lock().map_err(|e| match e {
        TryLockError::WouldBlock => conflict(),
        TryLockError::Error(e) => failure(e),
    })?;
    root.check().map_err(|_| conflict())?;
    Ok(directory)
}

fn plain(file: &File) -> bool {
    unsafe extern "C" {
        fn flistxattr(fd: i32, list: *mut std::ffi::c_char, size: usize) -> isize;
    }
    // SAFETY: size zero queries the list length without writing to a buffer.
    // Do not silently lose ACLs, labels, capabilities or user metadata.
    unsafe { flistxattr(file.as_raw_fd(), std::ptr::null_mut(), 0) == 0 }
}

fn identity(meta: &Metadata) -> (u64, u64) {
    (meta.dev(), meta.ino())
}

pub(super) struct Bound {
    file: File,
    info: Metadata,
}

impl Bound {
    pub(super) fn open(path: &Path) -> Result<Self, Error> {
        let info = fs::symlink_metadata(path).map_err(|_| unsafe_input())?;
        if !info.is_file() || info.nlink() != 1 || info.mode() & 0o7200 != 0o200 {
            return Err(unsafe_input());
        }
        let file = linux::open(path, false, "manuscript").map_err(|_| unsafe_input())?;
        if !plain(&file) {
            return Err(unsafe_input());
        }
        Ok(Self { file, info })
    }

    fn owns(&self, path: &Path) -> bool {
        fs::symlink_metadata(path).is_ok_and(|m| identity(&m) == identity(&self.info))
    }

    // Exchange updates ctime, but must not alter contents or permissions.
    fn unchanged(&self, path: &Path) -> bool {
        self.owns(path)
            && self.file.metadata().is_ok_and(|now| {
                identity(&self.info) == identity(&now)
                    && now.nlink() == 1
                    && now.len() == self.info.len()
                    && now.mode() == self.info.mode()
                    && now.uid() == self.info.uid()
                    && now.gid() == self.info.gid()
                    && now.mtime() == self.info.mtime()
                    && now.mtime_nsec() == self.info.mtime_nsec()
                    && plain(&self.file)
            })
    }

    pub(super) fn read(&self, path: &Path) -> Result<(linux::Stamp, Vec<u8>), Error> {
        if !self.unchanged(path) {
            return Err(conflict());
        }
        let data = linux::read_bytes(path, "manuscript").map_err(|_| conflict())?;
        if !self.unchanged(path) {
            return Err(conflict());
        }
        Ok(data)
    }

    pub(super) fn verify(&self, path: &Path, expected: &[u8]) -> Result<linux::Stamp, Error> {
        let (stamp, data) = self.read(path)?;
        if data != expected {
            return Err(conflict());
        }
        Ok(stamp)
    }

    // Pin a displaced name even if it is a symlink. O_PATH obtains only
    // an identity, with no device access and no traversal of the link.
    fn pin(path: &Path) -> io::Result<Self> {
        const O_PATH_NOFOLLOW: i32 = 0o10000000 | 0o400000;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(O_PATH_NOFOLLOW)
            .open(path)?;
        let info = file.metadata()?;
        Ok(Self { file, info })
    }
}

pub(super) struct Staged<'a> {
    pub(super) path: PathBuf,
    file: Bound,
    bytes: &'a [u8],
    complete: bool,
}

impl<'a> Staged<'a> {
    pub(super) fn create(
        parent: &Root,
        old: &Bound,
        bytes: &'a [u8],
        write: impl FnOnce(&mut File, &[u8]) -> io::Result<()>,
    ) -> Result<Self, Error> {
        let mut random = [0; 16];
        File::open("/dev/urandom")
            .and_then(|mut f| f.read_exact(&mut random))
            .map_err(failure)?;
        let name = format!(".lath-proof-{:032x}.tmp", u128::from_be_bytes(random));
        let path = linux::directory_handle(&parent.directory).join(name);
        let file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(&path)
            .map_err(failure)?;
        let info = file.metadata().map_err(failure)?;
        let mut staged = Self {
            path,
            file: Bound { file, info },
            bytes,
            complete: false,
        };
        if staged.file.info.uid() != old.info.uid()
            || staged.file.info.gid() != old.info.gid()
            || !plain(&staged.file.file)
        {
            return Err(unsafe_input());
        }
        let out = &mut staged.file.file;
        write(out, bytes).map_err(failure)?;
        out.set_permissions(old.info.permissions())
            .map_err(failure)?;
        out.sync_all().map_err(failure)?;
        staged.file.info = out.metadata().map_err(failure)?;
        if staged.file.info.mode() != old.info.mode() {
            return Err(unsafe_input());
        }
        staged.complete = true;
        staged.verify(&staged.path)?;
        Ok(staged)
    }

    pub(super) fn verify(&self, path: &Path) -> Result<linux::Stamp, Error> {
        self.file.verify(path, self.bytes)
    }

    fn recovery(&self) -> Error {
        let name = self.path.file_name().unwrap().to_string_lossy();
        error(
            "edit.recovery",
            &format!("inspect the manuscript and {name} before retrying"),
        )
    }

    pub(super) fn install(
        &self,
        directory: &File,
        target: &Path,
        old: &Bound,
    ) -> Result<(), Error> {
        self.verify(&self.path)?;
        write::exchange(directory, &self.path, target)
            .map_err(|_| error("edit.write", "atomic exchange failed"))?;
        if !old.owns(&self.path) {
            // If another writer won the last name lookup, return the entry
            // actually displaced by the exchange, never our older snapshot.
            let displaced = Bound::pin(&self.path).map_err(|_| self.recovery())?;
            self.restore(directory, target, &displaced)?;
            return Err(conflict());
        }
        Ok(())
    }

    pub(super) fn restore(&self, parent: &File, target: &Path, old: &Bound) -> Result<(), Error> {
        let recovery = || self.recovery();
        // A concurrent update through an already-open old descriptor belongs
        // to the user. Return that inode intact, never replay saved bytes.
        if !old.owns(&self.path) || self.verify(target).is_err() {
            return Err(recovery());
        }
        write::exchange(parent, &self.path, target).map_err(|_| recovery())?;
        if !old.owns(target) || self.verify(&self.path).is_err() {
            return Err(recovery());
        }
        parent.sync_all().map_err(|_| recovery())
    }
}

impl Drop for Staged<'_> {
    fn drop(&mut self) {
        // Never unlink the displaced manuscript or a substituted file.
        if !self.file.owns(&self.path) {
            return;
        }
        let ours = if self.complete {
            self.verify(&self.path).is_ok()
        } else {
            linux::read_bytes(&self.path, "partial")
                .is_ok_and(|(_, data)| self.bytes.starts_with(&data))
        };
        if ours && self.file.owns(&self.path) {
            let _ = fs::remove_file(&self.path);
        }
    }
}
