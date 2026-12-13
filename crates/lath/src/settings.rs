//! Shared, read-only discovery of v1 settings. See docs/specification/project.md.
//! A successfully resolved configuration says nothing about the lock, imports,
//! proof status or permission to execute code or write to the project.

use crate::Error;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, Metadata};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use toml::{Table, Value};

pub const ADVISORIES: &[&str] = &[
    "lint.shorthand",
    "lint.notation",
    "lint.mixed_notation",
    "lint.unused_variable",
    "lint.unused_assumption",
    "lint.duplicate_assumption",
    "lint.redundant_step",
    "lint.automation",
    "lint.vacuity",
    "lint.procedural",
    "lint.library_names",
];

#[derive(Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Level {
    Off,
    Warning,
    Error,
}

#[derive(Debug, Eq, PartialEq, Serialize)]
pub struct Package {
    pub name: String,
    pub version: String,
}

#[derive(Debug, Eq, PartialEq, Serialize)]
pub struct Dependency {
    pub path: String,
    pub version: String,
}

#[derive(Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Settings {
    pub schema: u8,
    pub package: Option<Package>,
    pub dependencies: BTreeMap<String, Dependency>,
    pub environment: &'static str,
    pub encoding: &'static str,
    pub formatter: &'static str,
    pub foundation: [&'static str; 3],
    pub budget: u16,
    pub budget_override: Option<u16>,
    pub depth: u8,
    pub advisories: BTreeMap<String, Level>,
    /// None means derive proof tests from the declarations.
    pub test_cases: Option<Vec<String>>,
    pub bibliography: Option<String>,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            schema: 1,
            package: None,
            dependencies: BTreeMap::new(),
            environment: "pinned",
            encoding: "UTF-8",
            formatter: "canonical",
            foundation: ["Classical.choice", "Quot.sound", "propext"],
            budget: 512,
            budget_override: None,
            depth: 8,
            advisories: ADVISORIES
                .iter()
                .map(|&id| (id.to_owned(), Level::Warning))
                .collect(),
            test_cases: None,
            bibliography: None,
        }
    }
}

#[derive(Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Configuration {
    pub root: PathBuf,
    pub origin: &'static str,
    pub manifest_sha256: Option<String>,
    pub settings_sha256: String,
    pub settings: Settings,
}

fn invalid(message: impl Into<String>) -> Error {
    Error::new(0, message)
}

// Validate before Path::components can normalize away empty or dot components.
// Absolute host inputs are permitted. A manifest may only name relative paths.
fn validate_path(text: &str, host: bool) -> Result<(), Error> {
    if host && text == "/" {
        return Ok(());
    }
    let path = if host {
        text.strip_prefix('/').unwrap_or(text)
    } else {
        text
    };
    if path.contains('\\')
        || path.contains('\0')
        || path.split('/').any(|part| {
            matches!(part, "" | "." | "..")
                || matches!(part.as_bytes(), [b'a'..=b'z' | b'A'..=b'Z', b':', ..])
        })
    {
        return Err(invalid(format!("unsafe project path {text:?}")));
    }
    Ok(())
}

/// Treat only ENOENT as absence. In particular, never skip a broken link.
pub(crate) fn inspect(path: &Path) -> Result<Option<Metadata>, Error> {
    match fs::symlink_metadata(path) {
        Ok(info) if info.is_symlink() => Err(invalid(format!("symlink at {}", path.display()))),
        Ok(info) => Ok(Some(info)),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(invalid(format!("cannot inspect {}: {err}", path.display()))),
    }
}

pub(crate) fn host_path(input: &Path) -> Result<PathBuf, Error> {
    validate_path(
        input
            .to_str()
            .ok_or_else(|| invalid("expected a UTF-8 path"))?,
        true,
    )?;
    let path = std::path::absolute(input).map_err(|err| invalid(err.to_string()))?;
    let mut prefix = PathBuf::new();
    for part in path.iter() {
        prefix.push(part);
        if inspect(&prefix)?.is_none() {
            return Err(invalid(format!("missing path {}", prefix.display())));
        }
    }
    Ok(path)
}

// Check every existing component. Bibliographies and case files are opened
// by their consumers, which must check existence and containment again.
fn relative(root: &Path, value: &Value, directory: bool) -> Result<String, Error> {
    let text = value
        .as_str()
        .ok_or_else(|| invalid("expected a relative path string"))?;
    validate_path(text, false)?;
    let mut path = root.to_owned();
    let mut parts = text.split('/').peekable();
    while let Some(part) = parts.next() {
        path.push(part);
        match inspect(&path)? {
            Some(info) if directory || parts.peek().is_some() => {
                if !info.is_dir() {
                    return Err(invalid(format!("expected directory {}", path.display())));
                }
            }
            Some(info) if !info.is_file() => return Err(invalid(format!("expected file {text}"))),
            None if directory => {
                return Err(invalid(format!("missing dependency directory {text}")))
            }
            _ => (),
        }
    }
    Ok(text.to_owned())
}

fn project_file(path: &Path) -> Result<bool, Error> {
    match inspect(path)? {
        Some(info) if !info.is_file() => Err(invalid(format!("expected file {}", path.display()))),
        Some(_) => Ok(true),
        None => Ok(false),
    }
}

// Discovery must reject the same ASCII aliases as package traversal even
// when neither canonical name exists. Inspect names only and stop at the
// same boundary as the canonical lookup.
fn check_metadata_names(dir: &Path) -> Result<(), Error> {
    const MARKERS: [[u8; 9]; 2] = [*b"lath.toml", *b"lath.lock"];
    let alias = || {
        invalid(format!(
            "package.unsafe_path: noncanonical metadata name in {}",
            dir.display()
        ))
    };
    let failed = |err| {
        invalid(format!(
            "cannot inspect metadata in {}: {err}",
            dir.display()
        ))
    };
    match fs::read_dir(dir) {
        Ok(mut entries) => {
            for _ in 0..256 {
                let Some(entry) = entries.next() else {
                    return Ok(());
                };
                let name = entry.map_err(failed)?.file_name();
                let bytes = name.as_encoded_bytes();
                if MARKERS
                    .iter()
                    .any(|canonical| bytes != canonical && bytes.eq_ignore_ascii_case(canonical))
                {
                    return Err(alias());
                }
            }
        }
        Err(err) if err.kind() == ErrorKind::PermissionDenied => (),
        Err(err) => return Err(failed(err)),
    }
    // Large or search-only directories need no further listing. Each
    // marker has eight letters, hence exactly 255 noncanonical spellings.
    let mut path = dir.to_owned();
    for canonical in MARKERS {
        for mask in 1..=u8::MAX {
            let mut name = canonical;
            for (bit, index) in [0, 1, 2, 3, 5, 6, 7, 8].into_iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    name[index].make_ascii_uppercase();
                }
            }
            path.push(std::str::from_utf8(&name).expect("ASCII metadata name"));
            match fs::symlink_metadata(&path) {
                Ok(_) => return Err(alias()),
                Err(err) if err.kind() == ErrorKind::NotFound => (),
                Err(err) => return Err(failed(err)),
            }
            path.pop();
        }
    }
    Ok(())
}

fn discover(target: &Path, explicit: Option<&Path>) -> Result<(PathBuf, Option<Vec<u8>>), Error> {
    let path = host_path(target)?;
    let root = explicit.map(host_path).transpose()?;
    if root.as_ref().is_some_and(|dir| !path.starts_with(dir)) {
        return Err(invalid("target outside explicit project root"));
    }
    let directory = match inspect(&path)? {
        Some(info) if info.is_file() => path.parent().ok_or_else(|| invalid("no parent"))?,
        Some(info) if info.is_dir() => path.as_path(),
        _ => return Err(invalid("expected a manuscript or project directory")),
    };
    for dir in directory.ancestors() {
        check_metadata_names(dir)?;
        let manifest = dir.join("lath.toml");
        let locked = project_file(&dir.join("lath.lock"))?;
        if project_file(&manifest)? {
            if root.as_deref().is_some_and(|r| r != dir) {
                return Err(invalid("target crosses a project boundary"));
            }
            #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
            let bytes = {
                use crate::module_files::linux;
                let directory = linux::directory(dir)?;
                let file = linux::directory_handle(&directory).join("lath.toml");
                linux::read_bytes(&file, "lath.toml")
                    .map_err(|e| {
                        invalid(format!("cannot read {}: {}", manifest.display(), e.message))
                    })?
                    .1
            };
            #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
            let bytes = fs::read(&manifest)
                .map_err(|err| invalid(format!("cannot read {}: {err}", manifest.display())))?;
            return Ok((dir.to_owned(), Some(bytes)));
        }
        if locked || root.as_deref() == Some(dir) {
            return Err(invalid(format!("missing {}", manifest.display())));
        }
    }
    if directory == path || root.is_some() {
        return Err(invalid("expected a project manifest"));
    }
    Ok((directory.to_owned(), None))
}

fn fields(table: &Table, allowed: &[&str]) -> Result<(), Error> {
    if let Some(key) = table.keys().find(|key| !allowed.contains(&key.as_str())) {
        return Err(invalid(format!("unknown setting {key}")));
    }
    Ok(())
}

fn table(value: &Value) -> Result<&Table, Error> {
    value.as_table().ok_or_else(|| invalid("expected a table"))
}

fn required<'a>(table: &'a Table, key: &str) -> Result<&'a Value, Error> {
    table
        .get(key)
        .ok_or_else(|| invalid(format!("missing {key}")))
}

pub(crate) fn identifier(name: &str) -> Result<String, Error> {
    if !name.starts_with(|c: char| c.is_ascii_alphabetic())
        || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Err(invalid("invalid package identifier"));
    }
    Ok(name.to_owned())
}

fn version(data: &Table) -> Result<String, Error> {
    let version = required(data, "version")?.as_str().unwrap_or_default();
    let mut parts = version.split('.');
    if parts.clone().count() != 3
        || !parts.all(|part| {
            !part.is_empty()
                && (!part.starts_with('0') || part == "0")
                && part.bytes().all(|b| b.is_ascii_digit())
        })
    {
        return Err(invalid("expected an exact three-part decimal version"));
    }
    Ok(version.to_owned())
}

fn budget(value: i64) -> Result<u16, Error> {
    if !(0..=4096).contains(&value) {
        return Err(invalid("search budget outside 0..4096"));
    }
    Ok(value as u16)
}

pub(crate) fn parse(root: &Path, bytes: &[u8]) -> Result<Settings, Error> {
    let text = std::str::from_utf8(bytes)
        .map_err(|e| Error::new(e.valid_up_to(), "expected UTF-8 lath.toml"))?;
    let manifest = text
        .parse::<Table>()
        .map_err(|e| Error::new(e.span().map_or(0, |span| span.start), e.message()))?;
    fields(
        &manifest,
        &[
            "schema",
            "package",
            "dependencies",
            "search",
            "lint",
            "test",
            "paper",
        ],
    )?;
    if required(&manifest, "schema")?.as_integer() != Some(1) {
        return Err(invalid("expected integer schema 1"));
    }
    let package = table(required(&manifest, "package")?)?;
    fields(package, &["name", "version"])?;
    let name = identifier(required(package, "name")?.as_str().unwrap_or_default())?;
    let mut out = Settings::default();
    if let Some(deps) = manifest.get("dependencies") {
        for (id, value) in table(deps)? {
            if id == &name {
                return Err(invalid("self dependency"));
            }
            let data = table(value)?;
            fields(data, &["path", "version"])?;
            out.dependencies.insert(
                identifier(id)?,
                Dependency {
                    path: relative(root, required(data, "path")?, true)?,
                    version: version(data)?,
                },
            );
        }
    }
    out.package = Some(Package {
        name,
        version: version(package)?,
    });
    if let Some(value) = manifest.get("search") {
        let search = table(value)?;
        fields(search, &["budget"])?;
        if let Some(b) = search.get("budget") {
            out.budget = budget(
                b.as_integer()
                    .ok_or_else(|| invalid("expected integer budget"))?,
            )?;
        }
    }
    if let Some(value) = manifest.get("lint") {
        let lint = table(value)?;
        fields(lint, &["levels"])?;
        if let Some(levels) = lint.get("levels") {
            for (id, level) in table(levels)? {
                let slot = out
                    .advisories
                    .get_mut(id)
                    .ok_or_else(|| invalid(format!("no advisory override for {id}")))?;
                *slot = match level.as_str() {
                    Some("off") => Level::Off,
                    Some("warning") => Level::Warning,
                    Some("error") => Level::Error,
                    _ => return Err(invalid(format!("invalid level for {id}"))),
                }
            }
        }
    }
    if let Some(value) = manifest.get("test") {
        let test = table(value)?;
        fields(test, &["cases"])?;
        if let Some(cases) = test.get("cases") {
            let mut seen = BTreeSet::new();
            let mut ordered = Vec::new();
            for case in cases
                .as_array()
                .ok_or_else(|| invalid("expected array of cases"))?
            {
                let path = relative(root, case, false)?;
                if !seen.insert(path.clone()) {
                    return Err(invalid(format!("duplicate test case {path}")));
                }
                ordered.push(path);
            }
            if ordered.is_empty() {
                return Err(invalid("empty test case selection"));
            }
            out.test_cases = Some(ordered);
        }
    }
    if let Some(value) = manifest.get("paper") {
        let paper = table(value)?;
        fields(paper, &["bibliography"])?;
        if let Some(file) = paper.get("bibliography") {
            out.bibliography = Some(relative(root, file, false)?);
        }
    }
    Ok(out)
}

pub(crate) fn sha256(data: &[u8]) -> String {
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(data) {
        write!(hex, "{byte:02x}").expect("writing to String cannot fail");
    }
    hex
}

/// Resolve a standalone file or the nearest enclosing project. The raw digest
/// covers every manifest byte. The effective digest covers compact JSON with
/// sorted keys, including any explicit override and no absolute host paths.
pub fn resolve(
    target: &Path,
    root: Option<&Path>,
    budget_override: Option<u16>,
) -> Result<Configuration, Error> {
    let (root, bytes) = discover(target, root)?;
    configure(root, bytes.as_deref(), budget_override)
}

pub(crate) fn configure(
    root: PathBuf,
    bytes: Option<&[u8]>,
    budget_override: Option<u16>,
) -> Result<Configuration, Error> {
    let mut settings = match bytes {
        Some(raw) => parse(&root, raw)?,
        None => Settings::default(),
    };
    if let Some(n) = budget_override {
        settings.budget = budget(n.into())?;
        settings.budget_override = Some(n);
    }
    let effective = serde_json::to_value(&settings).map_err(|err| invalid(err.to_string()))?;
    Ok(Configuration {
        root,
        origin: if bytes.is_some() {
            "lath.toml"
        } else {
            "standalone"
        },
        manifest_sha256: bytes.map(sha256),
        settings_sha256: sha256(effective.to_string().as_bytes()),
        settings,
    })
}
