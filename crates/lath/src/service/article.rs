//! Build an article entirely from held inputs. The CLI may separately
//! publish one generated TeX or HTML file. No service request can select a path.
use super::{Call, Fault, Session};
use crate::{
    module_files::linux::{self, directory_handle},
    paper,
    settings::{self, sha256},
};
use serde_json::{json, Value};
use std::{
    ffi::{c_char, c_int, c_uint, CString},
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::{
        fd::AsRawFd,
        unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    },
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

impl Session {
    pub(super) fn article(&mut self, call: &Call, root: Option<&Path>) -> Result<Value, Fault> {
        if call.unit.ends_with(".lean") {
            return Err(Fault::params("Expected a Lath manuscript"));
        }
        let mut article = match root {
            Some(path) => paper::render_session(
                path,
                Some(self.worker()?),
                &[],
                Some(&call.receipt),
                call.html,
            ),
            None => paper::standalone(
                &call.source,
                &call.unit,
                &call.receipt,
                Some(self.worker()?),
                call.html,
            ),
        }?;
        let unavailable = article["claims"]
            .as_object()
            .is_none_or(|claims| claims.values().any(|c| c["state"] == "unavailable"));
        if unavailable || article["diagnostics"] != json!([]) {
            return Err(Fault::unavailable(
                "paper.backend_unavailable",
                "Unable to verify every required declaration in the current session",
            ));
        }
        let text = article["tex"]
            .as_str()
            .ok_or_else(|| Fault::unavailable("document.incomplete", "The article has no TeX"))?;
        article["texSha256"] = json!(sha256(text.as_bytes()));
        article["paperSnapshot"] = article["snapshot"].take();
        article["snapshot"] = call.receipt["snapshot"].clone();
        article["revision"] = call.receipt["revisions"]
            .get(&call.unit)
            .unwrap_or(&call.receipt["snapshot"])
            .clone();
        article["exitCode"] = json!(0);
        article["output"] = Value::Null;
        Ok(article)
    }
}

const FILE: &str = "article.tex";

fn unsafe_output() -> Fault {
    Fault::new(
        "document.output",
        "Expected a new generated directory under a stable parent, outside locked dependencies",
    )
}

fn output_error<T>(_: T) -> Fault {
    unsafe_output()
}

fn same(a: &File, b: &File) -> bool {
    matches!((a.metadata(),b.metadata()),(Ok(x),Ok(y)) if x.dev()==y.dev() && x.ino()==y.ino())
}

fn owns(file: &File, path: &Path) -> bool {
    matches!((file.metadata(),fs::symlink_metadata(path)),(Ok(x),Ok(y)) if x.dev()==y.dev() && x.ino()==y.ino())
}

// A root package can own newly generated output. Its declared children,
// however, are content-pinned in the parent lock. Check every ancestor
// manifest so a nested project cannot hide an enclosing dependency.
fn location(output: &Path, file: &str) -> Result<PathBuf, Fault> {
    let raw = output.to_str().ok_or_else(unsafe_output)?;
    if raw.len() > 4096
        || raw.contains(['\\', ':'])
        || raw.chars().any(char::is_control)
        || raw.strip_prefix('/').unwrap_or(raw).split('/').any(|c| {
            matches!(
                c.to_ascii_lowercase().as_str(),
                "" | "." | ".." | ".git" | "lath.lock" | "lath.toml"
            )
        })
    {
        return Err(unsafe_output());
    }
    let path = std::path::absolute(output).map_err(output_error)?;
    // An output relative to a process already inside Git metadata must
    // receive the same treatment as the corresponding absolute path.
    if path
        .components()
        .any(|part| part.as_os_str().eq_ignore_ascii_case(".git"))
    {
        return Err(unsafe_output());
    }
    let name = path
        .file_name()
        .and_then(|f| f.to_str())
        .ok_or_else(unsafe_output)?;
    if name.to_ascii_lowercase().ends_with(".lath") || name.to_ascii_lowercase().ends_with(".lean")
    {
        return Err(unsafe_output());
    }
    for ancestor in path.ancestors().skip(1) {
        let dir = linux::directory(ancestor).map_err(output_error)?;
        let held = directory_handle(&dir);
        let manifest = held.join("lath.toml");
        if settings::inspect(&manifest)
            .map_err(output_error)?
            .is_none()
        {
            continue;
        }
        let (_, bytes) = linux::read_bytes(&manifest, "lath.toml").map_err(output_error)?;
        let settings = settings::parse(&held, &bytes).map_err(output_error)?;
        let relative = path.strip_prefix(ancestor).map_err(output_error)?;
        let locked = settings::inspect(&held.join("lath.lock"))
            .map_err(output_error)?
            .is_some();
        if relative.components().count() > 48
            || relative.join(file).as_os_str().len() > 4096
            || (locked
                && settings
                    .dependencies
                    .values()
                    .any(|p| relative.starts_with(&p.path)))
            || settings
                .test_cases
                .iter()
                .flatten()
                .chain(settings.bibliography.iter())
                .any(|p| Path::new(p).starts_with(relative))
        {
            return Err(unsafe_output());
        }
    }
    Ok(path)
}

fn absent(parent: &File, name: &str) -> Result<(), Fault> {
    for entry in fs::read_dir(directory_handle(parent)).map_err(output_error)? {
        if entry
            .map_err(output_error)?
            .file_name()
            .as_encoded_bytes()
            .eq_ignore_ascii_case(name.as_bytes())
        {
            return Err(unsafe_output());
        }
    }
    Ok(())
}

// Atomically install a completed directory. The two names are each one
// component under the same pinned parent. Never replace a racing destination.
fn install(parent: &File, from: &Path, to: &str) -> Result<(), Fault> {
    unsafe extern "C" {
        fn renameat2(
            oldfd: c_int,
            oldpath: *const c_char,
            newfd: c_int,
            newpath: *const c_char,
            flags: c_uint,
        ) -> c_int;
    }
    const RENAME_NOREPLACE: c_uint = 1;
    let old = CString::new(from.file_name().unwrap().as_encoded_bytes()).map_err(output_error)?;
    let new = CString::new(to).map_err(output_error)?;
    let fd = parent.as_raw_fd();
    // SAFETY: both C strings and the held directory are live throughout the call.
    if unsafe { renameat2(fd, old.as_ptr(), fd, new.as_ptr(), RENAME_NOREPLACE) } != 0 {
        return Err(unsafe_output());
    }
    Ok(())
}

struct Stage {
    filename: &'static str,
    path: PathBuf,
    dir: File,
    file: Option<File>,
    installed: bool,
}

impl Stage {
    fn write(parent: &File, filename: &'static str, bytes: &[u8]) -> Result<Self, Fault> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let suffix = NEXT.fetch_add(1, Ordering::Relaxed);
        let path =
            directory_handle(parent).join(format!(".lath-paper-{}-{suffix}", std::process::id()));
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&path)
            .map_err(output_error)?;
        let held = linux::open(&path, true, "article").map_err(output_error)?;
        let dir = File::open(directory_handle(&held)).map_err(output_error)?;
        let mut stage = Self {
            filename,
            path,
            dir,
            file: None,
            installed: false,
        };
        let file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(directory_handle(&stage.dir).join(filename))
            .map_err(output_error)?;
        stage.file = Some(file);
        let file = stage.file.as_mut().unwrap();
        file.write_all(bytes).map_err(output_error)?;
        file.sync_all().map_err(output_error)?;
        stage.dir.sync_all().map_err(output_error)?;
        Ok(stage)
    }

    fn check(&self, path: &Path, bytes: &[u8]) -> Result<(), Fault> {
        let dir = directory_handle(&self.dir);
        let file =
            linux::open(&dir.join(self.filename), false, self.filename).map_err(output_error)?;
        if !owns(&self.dir, path)
            || !same(self.file.as_ref().ok_or_else(unsafe_output)?, &file)
            || file.metadata().map_err(output_error)?.nlink() != 1
            || fs::read_dir(&dir).map_err(output_error)?.count() != 1
        {
            return Err(unsafe_output());
        }
        let mut contents = Vec::new();
        file.take(bytes.len() as u64 + 1)
            .read_to_end(&mut contents)
            .map_err(output_error)?;
        if contents != bytes {
            return Err(unsafe_output());
        }
        Ok(())
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        if self.installed || !owns(&self.dir, &self.path) {
            return;
        }
        let entry = directory_handle(&self.dir).join(self.filename);
        if let Some(file) = &self.file {
            if !owns(file, &entry) {
                return;
            }
            let _ = fs::remove_file(entry);
        }
        let _ = fs::remove_dir(&self.path);
    }
}

pub(super) fn publish(reply: &mut Value, output: &Path) -> Result<(), Fault> {
    let result = &reply["result"];
    let (filename, field, hash) = if result.get("html").is_some() {
        ("article.html", "html", "htmlSha256")
    } else {
        (FILE, "tex", "texSha256")
    };
    let text = result[field].as_str().ok_or_else(unsafe_output)?;
    let bytes = text.as_bytes();
    let digest = sha256(bytes);
    if reply["command"] != "doc"
        || reply["exitCode"] != 0
        || result["exitCode"] != 0
        || result["format"] != "lath.paper"
        || result["version"] != 1
        || result[hash] != digest
        || !result["snapshot"].is_string()
        || result["snapshot"] != reply["snapshot"]
        || !result["output"].is_null()
        || result["diagnostics"] != json!([])
    {
        return Err(unsafe_output());
    }
    let path = location(output, filename)?;
    let base = path.parent().ok_or_else(unsafe_output)?;
    let name = path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(unsafe_output)?;
    let held = linux::directory(base).map_err(output_error)?;
    let parent = File::open(directory_handle(&held)).map_err(output_error)?;
    parent.try_lock().map_err(output_error)?;
    absent(&parent, name)?;
    let mut stage = Stage::write(&parent, filename, bytes)?;
    stage.check(&stage.path, bytes)?;
    if location(output, filename)? != path
        || !same(&parent, &linux::directory(base).map_err(output_error)?)
    {
        return Err(unsafe_output());
    }
    absent(&parent, name)?;
    install(&parent, &stage.path, name)?;
    stage.installed = true;
    parent.sync_all().map_err(output_error)?;
    stage.check(&path, bytes)?;
    reply["result"]["output"] = json!({"file":filename,"sha256":digest});
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{modules, Error};
    use std::os::unix::fs::symlink;

    struct Scratch(PathBuf);
    impl Scratch {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let dir = std::env::temp_dir().join(format!(
                "lath-doc-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&dir).unwrap();
            Self(dir)
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn draft(source: &str) -> Result<Value, Error> {
        let receipt = json!({"snapshot":"s","lockSha256":null,"mode":"standalone",
            "revisions":{"Main.lath":sha256(source.as_bytes())},"settings":{"budget":512}});
        paper::standalone(source, "Main.lath", &receipt, None, false)
    }

    #[test]
    fn isolated_references_and_claims() {
        let source = concat!(
            "title \"One & two\"\nlemma keep\nlet n : ℕ\nshow n = n\n",
            "proof\nby ?later\nend\nreference keep\n"
        );
        let result = draft(source).unwrap();
        let claim = &result["claims"]["Projection.keep"];
        assert_eq!(claim["path"], "Main.lath");
        assert_eq!(claim["state"], "incomplete");
        assert_eq!(claim["holes"][0]["name"], "?later");
        assert_eq!(claim["verified"], false);
        assert_eq!(result["verified"], false);
        assert_eq!(result["references"][0]["target"], "Projection.keep");
        assert!(result["tex"].as_str().unwrap().contains(r"One \& two"));
        assert!(draft("cite Unknown\n")
            .unwrap_err()
            .message
            .starts_with("document.unresolved:"));
        assert!(draft("reference missing\n").is_err());
        assert!(draft("bibliography sources\n").is_err());
    }

    #[test]
    fn isolated_manuscripts_cannot_publish_or_import() {
        let source = include_str!("../../examples/explicit/sets.lath");
        let (link, _) = modules::isolated_manuscript(source, "Sets.lath").unwrap();
        assert_eq!(link["exports"], json!([]));
        assert!(link["declarations"]
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d["exported"] == false));
        assert!(modules::standalone(source)
            .unwrap_err()
            .message
            .starts_with("module.signature_leak:"));
        assert!(draft(source).is_ok());
        for directive in ["import Base", "export n"] {
            let invalid = format!("{directive}\ndefine n : ℕ = 0\n");
            assert!(draft(&invalid)
                .unwrap_err()
                .message
                .starts_with("module.namespace:"));
        }
    }

    fn reply() -> Value {
        let tex = "\\end{document}\n";
        json!({"command":"doc","snapshot":"s","exitCode":0,"result":{
            "format":"lath.paper","version":1,"tex":tex,"texSha256":sha256(tex.as_bytes()),
            "snapshot":"s","output":null,"diagnostics":[],"exitCode":0}})
    }

    #[test]
    fn output_never_replaces_or_follows_links() {
        let scratch = Scratch::new();
        let root = &scratch.0;
        let output = root.join("Generated");
        let mut report = reply();
        publish(&mut report, &output).unwrap();
        let text = fs::read(output.join(FILE)).unwrap();
        assert_eq!(report["result"]["output"]["sha256"], sha256(&text));
        assert_eq!(report["result"]["output"]["file"], FILE);
        assert_eq!(fs::read_dir(&output).unwrap().count(), 1);
        let unrelated = root.join("Note.lath");
        fs::write(&unrelated, b"keep").unwrap();
        symlink(&output, root.join("alias")).unwrap();
        symlink(root.join("missing"), root.join("dangling")).unwrap();
        for name in [
            "Generated",
            "generated",
            "Note.lath",
            "alias",
            "alias/sub",
            "dangling",
            "Generated/../other",
            "absent/child",
            ".git",
            "lath.toml",
            "lath.lock",
        ] {
            assert_eq!(
                publish(&mut reply(), &root.join(name)).unwrap_err().code,
                "document.output",
                "{name}"
            );
        }
        let mut changed = reply();
        changed["result"]["tex"] = json!("replaced");
        assert!(publish(&mut changed, &root.join("Other")).is_err());
        assert!(!root.join("Other").exists());
        assert_eq!(text, fs::read(output.join(FILE)).unwrap());
        assert_eq!(fs::read(unrelated).unwrap(), b"keep");
    }

    #[test]
    fn protects_locked_dependencies_and_declared_inputs() {
        let scratch = Scratch::new();
        let root = &scratch.0;
        fs::create_dir(root.join("Vendor")).unwrap();
        let manifest = concat!(
            "schema = 1\n[package]\nname = \"Study\"\nversion = \"1.0.0\"\n",
            "[dependencies]\nOther = {path=\"Vendor\",version=\"1.0.0\"}\n",
            "[test]\ncases=[\"cases/input.json\"]\n",
            "[paper]\nbibliography = \"bib/sources.bib\"\n"
        );
        fs::write(root.join("lath.toml"), manifest).unwrap();
        fs::write(root.join("lath.lock"), b"lock").unwrap();
        for path in ["Vendor/new", "cases", "bib"] {
            assert!(publish(&mut reply(), &root.join(path)).is_err());
            assert!(!root.join(path).exists());
        }
        publish(&mut reply(), &root.join("Doc")).unwrap();
        assert_eq!(fs::read(root.join("lath.lock")).unwrap(), b"lock");
        assert_eq!(
            fs::read_to_string(root.join("lath.toml")).unwrap(),
            manifest
        );
    }
}
