//! One-shot publication of a checked local proof edit. Only the proof
//! service can issue a RepairPermit. Never accept a deserialized verdict.
mod storage;
#[cfg(test)]
mod tests;

use super::{error, files, input, linux, settings, sha256, write, Configuration, Root};
use crate::{service::RepairPermit, Error};
use serde_json::Value;
use std::{
    fs::File,
    io::{self, Write},
    path::{Path, PathBuf},
};
use storage::{Bound, Staged};

fn conflict() -> Error {
    error("edit.conflict", "the manuscript or its inputs changed")
}

fn unsafe_input() -> Error {
    error(
        "edit.unsafe",
        "unsupported manuscript path, permissions or metadata",
    )
}

fn failure(_: io::Error) -> Error {
    error("edit.write", "cannot publish a checked proof edit")
}

pub(crate) struct Capture {
    parent: Root,
    root: Root,
    target: PathBuf,
    path: PathBuf,
    explicit_root: Option<PathBuf>,
    config: Configuration,
    project: Option<files::Capture>,
    original: Bound,
    stamp: linux::Stamp,
    source: String,
    unit: String,
    receipt: Value,
}

impl Capture {
    /// Pin the file before verification. The caller cannot construct a
    /// capture from a path and revision supplied after verification.
    pub(crate) fn open(
        target: &Path,
        root: Option<&Path>,
        budget: Option<u16>,
    ) -> Result<(Self, String, String, Value), Error> {
        let path = settings::host_path(target).map_err(|_| unsafe_input())?;
        let parent = Root::open(path.parent().ok_or_else(unsafe_input)?)?;
        let target = linux::directory_handle(&parent.directory)
            .join(path.file_name().ok_or_else(unsafe_input)?);
        let original = Bound::open(&target)?;
        let (stamp, bytes) = original.read(&target)?;
        let input::Snapshot {
            directory,
            config,
            project,
            source,
            unit,
            receipt,
        } = input::capture(&path, root, budget)?;
        if unit.ends_with(".lean") || (project.is_some() && !unit.ends_with(".lath")) {
            return Err(unsafe_input());
        }
        if bytes != source.as_bytes() || receipt["revisions"][&unit] != sha256(&bytes) {
            return Err(conflict());
        }
        let capture = Self {
            parent,
            root: directory,
            target,
            path,
            explicit_root: root.map(Path::to_owned),
            config,
            project,
            original,
            stamp,
            source: source.clone(),
            unit: unit.clone(),
            receipt: receipt.clone(),
        };
        capture.recheck()?;
        Ok((capture, source, unit, receipt))
    }

    /// Resolve the proposed manuscript in the exact captured module graph.
    pub(crate) fn links(&self, proposed: &str) -> Result<Option<Value>, Error> {
        let Some(project) = &self.project else {
            return Ok(None);
        };
        if proposed.len() > linux::FILE_LIMIT as usize {
            return Err(unsafe_input());
        }
        project.edited_size(&self.unit, proposed.len())?;
        let mut sources = project.members[""].sources.clone();
        sources.insert(self.unit.clone(), proposed.to_owned());
        let packages = project.packages(&sources);
        crate::modules::link_packages(&packages, self.config.manifest_sha256.as_deref()).map(Some)
    }

    fn inputs(&self) -> Result<(), Error> {
        let config = settings::resolve(
            &self.path,
            self.explicit_root.as_deref(),
            self.config.settings.budget_override,
        )
        .map_err(|_| conflict())?;
        if config != self.config {
            return Err(conflict());
        }
        if let Some(project) = &self.project {
            self.root.recheck(None, project).map_err(|_| conflict())?;
        }
        self.root.check().map_err(|_| conflict())?;
        self.parent.check().map_err(|_| conflict())
    }

    fn recheck(&self) -> Result<(), Error> {
        self.inputs()?;
        let (stamp, bytes) = self.original.read(&self.target)?;
        if stamp != self.stamp || bytes != self.source.as_bytes() {
            return Err(conflict());
        }
        Ok(())
    }

    fn locks(&self) -> Result<Vec<File>, Error> {
        // Nonblocking flock on directories survives inode replacement.
        // Cover child relocks and standalone writers in the containing folder.
        let mut locks = vec![storage::lock(&self.root)?];
        if let Some(project) = &self.project {
            for member in project.members.keys().filter(|k| !k.is_empty()) {
                let dir = Root::open(&self.root.path.join(member)).map_err(|_| conflict())?;
                locks.push(storage::lock(&dir)?);
            }
        }
        if self.parent.path != self.root.path {
            locks.push(storage::lock(&self.parent)?);
        }
        Ok(locks)
    }

    /// Consume both the pinned original and the service's active audit.
    /// No public path accepts arbitrary replacement bytes or JSON evidence.
    pub(crate) fn publish(self, permit: &mut RepairPermit<'_>) -> Result<Value, Error> {
        if permit.unit() != self.unit
            || permit.original() != self.source
            || self.receipt["snapshot"] != permit.snapshot()
        {
            return Err(conflict());
        }
        let proposed = permit.proposed().to_owned();
        self.commit(
            &proposed,
            || permit.check(),
            |file, bytes| file.write_all(bytes),
            File::sync_all,
        )
    }

    fn commit(
        mut self,
        proposed: &str,
        mut authorize: impl FnMut() -> Result<(), Error>,
        write: impl FnOnce(&mut File, &[u8]) -> io::Result<()>,
        sync: impl FnOnce(&File) -> io::Result<()>,
    ) -> Result<Value, Error> {
        authorize()?;
        if proposed.len() > linux::FILE_LIMIT as usize {
            return Err(unsafe_input());
        }
        if let Some(project) = &self.project {
            project.edited_size(&self.unit, proposed.len())?;
        }
        let _locks = self.locks()?;
        self.recheck()?;
        if proposed == self.source {
            authorize()?;
            return Ok(self.receipt);
        }
        let staged = Staged::create(&self.parent, &self.original, proposed.as_bytes(), write)?;
        authorize()?;
        self.recheck()?;
        let directory =
            File::open(linux::directory_handle(&self.parent.directory)).map_err(failure)?;
        staged.install(&directory, &self.target, &self.original)?;

        // The old file remains at the private staging name until the new
        // directory entry is durable and every input has been reopened.
        let result = (|| {
            let old_stamp = self.original.verify(&staged.path, self.source.as_bytes())?;
            let stamp = staged.verify(&self.target)?;
            let standalone = if let Some(project) = &mut self.project {
                project.edited(&self.unit, proposed, stamp)?;
                None
            } else {
                Some(stamp)
            };
            sync(&directory).map_err(failure)?;
            self.inputs()?;
            self.receipt = match &self.project {
                Some(project) => {
                    input::locked(&self.config, project, Some((&self.unit, proposed)))?
                }
                None => input::memory(proposed, &self.unit, self.config.settings.budget_override)?,
            };
            authorize()?;
            self.inputs()?;
            // A full project reread can be slow. Observe cancellation again
            // before the final, bounded checks of the two exchanged names.
            authorize()?;
            let installed = staged.verify(&self.target)?;
            let expected = standalone
                .as_ref()
                .or_else(|| self.project.as_ref()?.stamp(&self.unit));
            if expected != Some(&installed)
                || self.original.verify(&staged.path, self.source.as_bytes())? != old_stamp
            {
                return Err(conflict());
            }
            std::fs::remove_file(&staged.path).map_err(failure)
        })();

        if let Err(problem) = result {
            staged.restore(&directory, &self.target, &self.original)?;
            return Err(problem);
        }
        Ok(self.receipt)
    }
}
