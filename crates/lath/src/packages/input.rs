//! Capture the input before parsing it. An invalid manuscript can still
//! have a revision. A receipt identifies the input and never proves it.

use super::{
    digest, error, files::Capture, join, linux, package_environment, settings, sha256,
    Configuration, Root,
};
use crate::Error;
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

fn receipt(
    config: &Configuration,
    revisions: BTreeMap<String, String>,
    lock: Option<String>,
    resources: &BTreeMap<String, String>,
    pins: &Value,
) -> Value {
    let mut record = json!({
        "version": 1,
        "mode": if lock.is_some() { "project" } else { "standalone" },
        "manifestSha256": config.manifest_sha256,
        "lockSha256": lock,
        "settings": config.settings,
        "settingsSha256": config.settings_sha256,
        "environmentSha256": digest(pins),
        "revisions": revisions,
        "inputs": resources,
    });
    record["snapshot"] = json!(digest(&record));
    record
}

/// Identity of an in-memory standalone document. The logical unit never
/// authorizes filesystem access. No project is inferred from this string.
pub fn memory(source: &str, unit: &str, budget: Option<u16>) -> Result<Value, Error> {
    if unit.trim().is_empty() || unit.len() > 4096 || unit.chars().any(char::is_control) {
        return Err(error("package.unit", "invalid document identity"));
    }
    if source.len() as u64 > linux::FILE_LIMIT {
        return Err(error("package.limit", unit));
    }
    let config = settings::configure(Default::default(), None, budget)?;
    let revisions = BTreeMap::from([(unit.to_owned(), sha256(source.as_bytes()))]);
    Ok(receipt(
        &config,
        revisions.clone(),
        None,
        &revisions,
        &package_environment::pins()?,
    ))
}

// The source graph and its receipt must refer to one capture. Never reopen
// the project to derive revisions for an already captured graph.
pub(super) fn locked(
    config: &Configuration,
    captured: &Capture,
    target: Option<(&str, &str)>,
) -> Result<Value, Error> {
    let member = &captured.members[""];
    if member.config.manifest_sha256 != config.manifest_sha256 {
        return Err(error("package.changed", "lath.toml"));
    }
    let pins = package_environment::pins()?;
    let lock = captured.lock(&pins, false)?;
    let mut revisions = BTreeMap::new();
    for (path, package) in &captured.members {
        for local in package.sources.keys() {
            revisions.insert(join(path, local), package.files[local].clone());
        }
    }
    if let Some((unit, source)) = target {
        if unit.ends_with(".lath") {
            if member.sources.get(unit).map(String::as_str) != Some(source) {
                return Err(error("package.changed", unit));
            }
        } else {
            // An explicitly selected Lean file is an additional input.
            revisions.insert(unit.to_owned(), sha256(source.as_bytes()));
        }
    }
    Ok(receipt(
        config,
        revisions,
        Some(sha256(&lock.bytes)),
        &member.files,
        &pins,
    ))
}

pub(super) struct Snapshot {
    pub directory: Root,
    pub config: Configuration,
    pub project: Option<Capture>,
    pub source: String,
    pub unit: String,
    pub receipt: Value,
}

/// Identify the same project even when no particular file is selected.
/// Keep input identity available for link errors and malformed sources.
pub(crate) fn project_input(
    target: &Path,
    root: Option<&Path>,
    budget: Option<u16>,
) -> Result<(std::path::PathBuf, Value), Error> {
    let config = settings::resolve(target, root, budget)?;
    if config.manifest_sha256.is_none() || settings::host_path(target)? != config.root {
        return Err(error("package.unsafe_path", "expected a project root"));
    }
    let directory = Root::open(&config.root)?;
    let captured = directory.capture(None)?;
    let record = locked(&config, &captured, None).and_then(|record| {
        package_environment::validate()?;
        Ok(record)
    });
    directory.recheck(None, &captured)?;
    if settings::resolve(target, root, budget)? != config {
        return Err(error("package.changed", "discovery"));
    }
    directory.check()?;
    Ok((config.root, record?))
}

/// Open an exact CLI or explicitly rooted service input with the same
/// discovery and lock rules as a build. Check the held directory and
/// reopen the source even when evaluation returned a diagnostic.
pub fn input(
    target: &Path,
    root: Option<&Path>,
    budget: Option<u16>,
) -> Result<(String, String, Value), Error> {
    let snapshot = capture(target, root, budget)?;
    Ok((snapshot.source, snapshot.unit, snapshot.receipt))
}

pub(super) fn capture(
    target: &Path,
    root: Option<&Path>,
    budget: Option<u16>,
) -> Result<Snapshot, Error> {
    let config = settings::resolve(target, root, budget)?;
    let path = settings::host_path(target)?;
    let unit = path
        .strip_prefix(&config.root)
        .ok()
        .and_then(Path::to_str)
        // The reference repair transcript uses an extensionless temporary
        // file. Only a locked root restricts which inputs can be selected.
        .filter(|s| {
            !s.is_empty()
                && (config.manifest_sha256.is_none()
                    || s.ends_with(".lath")
                    || s.ends_with(".lean"))
        })
        .ok_or_else(|| error("package.unsafe_path", "expected a manuscript"))?;
    let directory = Root::open(&config.root)?;
    let original = linux::load(&directory.directory, unit)?;
    let project = config
        .manifest_sha256
        .as_ref()
        .map(|_| directory.capture(None))
        .transpose()?;
    let outcome = if let Some(captured) = &project {
        let result = locked(&config, captured, Some((unit, &original.1))).and_then(|receipt| {
            package_environment::validate()?;
            Ok(receipt)
        });
        directory.recheck(None, captured)?;
        result
    } else {
        memory(&original.1, unit, budget)
    };
    if linux::load(&directory.directory, unit).as_ref().ok() != Some(&original)
        || settings::resolve(target, root, budget).as_ref().ok() != Some(&config)
    {
        return Err(error("package.changed", unit));
    }
    directory.check()?;
    Ok(Snapshot {
        directory,
        config,
        project,
        source: original.1,
        unit: unit.to_owned(),
        receipt: outcome?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binds_unit_bytes_and_explicit_budget() {
        let original = memory("theorem open", "Main.lath", None).unwrap();
        assert_eq!(original["mode"], "standalone");
        assert!(original["lockSha256"].is_null());
        assert_eq!(original["settings"]["budget"], 512);
        assert_eq!(original["revisions"]["Main.lath"], sha256(b"theorem open"));
        for receipt in [
            memory("theorem open", "Other.lath", None).unwrap(),
            memory("theorem open\r\n", "Main.lath", None).unwrap(),
            memory("theorem open", "Main.lath", Some(512)).unwrap(),
            memory("theorem open", "Main.lath", Some(0)).unwrap(),
        ] {
            assert_ne!(original["snapshot"], receipt["snapshot"]);
        }
        assert!(memory("x", "", None).is_err());
        assert!(memory("x", "Main.lath", Some(4097)).is_err());
    }
}
