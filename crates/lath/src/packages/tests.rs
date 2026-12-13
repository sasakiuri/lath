use super::*;
use std::fs;
use std::os::unix::{fs::symlink, net::UnixListener};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "lath-package-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn put(&self, name: &str, data: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, data).unwrap();
    }

    fn package(&self, path: &str, name: &str, deps: &[(&str, &str)]) {
        let mut text =
            format!("schema=1\n[package]\nname=\"{name}\"\nversion=\"1.0.0\"\n[dependencies]\n");
        for (name, path) in deps {
            text.push_str(&format!("{name}={{path=\"{path}\",version=\"1.0.0\"}}\n"));
        }
        self.put(&join(path, "lath.toml"), &text);
    }

    fn root(&self) -> Root {
        Root::open(&self.0).unwrap()
    }

    fn link(&self) -> Result<Value, Error> {
        let capture = self.root().capture(None)?;
        let lock = capture.lock(&Value::Null, true)?;
        capture.link(&capture.members[""].config, lock, &Value::Null)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

const INITIAL: &[u8] = b"schema=1\n[package]\nname=\"Study\"\nversion=\"1.0.0\"\n";

#[test]
fn interrupted_initialization_is_recoverable() {
    for replaced in [false, true] {
        let fixture = Fixture::new();
        let root = fixture.root();
        let directory = write::exclusive(&root).unwrap();
        let target = root.path.join("lath.lock");
        fixture.put("A.lath", "define a : ℕ = 0\n");
        let prior = root.capture(Some(INITIAL)).unwrap();
        let result =
            write::publish_with_sync(&root, &directory, &prior, Some(INITIAL), b"lock", |dir| {
                // Discovery must not treat an interrupted init as a standalone
                // file. A concurrent manifest or replacement must survive.
                assert!(settings::resolve(&root.path.join("A.lath"), None, None).is_err());
                fixture.put("lath.toml", "concurrent");
                if replaced {
                    fixture.put("other", "lock");
                    fs::rename(root.path.join("other"), &target).unwrap();
                }
                dir.sync_all()
            });
        assert!(result.is_err());
        assert_eq!(
            fs::read(root.path.join("lath.toml")).unwrap(),
            b"concurrent"
        );
        assert_eq!(target.exists(), replaced);
    }
}

#[test]
fn failed_publication_restores_original_metadata() {
    use std::os::unix::fs::MetadataExt;
    for fail_at in [1, 2] {
        let fixture = Fixture::new();
        let root = fixture.root();
        let dir = write::exclusive(&root).unwrap();
        let prior = root.capture(Some(INITIAL)).unwrap();
        let mut count = 0;
        let result = write::publish_with_sync(&root, &dir, &prior, Some(INITIAL), b"lock", |d| {
            count += 1;
            if count == fail_at {
                return Err(std::io::Error::other("simulated sync failure"));
            }
            d.sync_all()
        });
        assert!(result.unwrap_err().message.starts_with("package.write:"));
        assert_eq!(count, fail_at);
        assert_eq!(fs::read_dir(&root.path).unwrap().count(), 0);
        write::publish(&root, &dir, &prior, Some(INITIAL), b"lock").unwrap();
        let path = root.path.join("lath.lock");
        let old = fs::metadata(&path).unwrap().ino();
        let prior = root.capture(None).unwrap();
        let result = write::publish_with_sync(&root, &dir, &prior, None, b"replacement", |_| {
            assert_eq!(fs::read(&path).unwrap(), b"replacement");
            Err(std::io::Error::other("simulated sync failure"))
        });
        assert!(result.unwrap_err().message.starts_with("package.write:"));
        assert_eq!(fs::read(&path).unwrap(), b"lock");
        assert_eq!(fs::metadata(&path).unwrap().ino(), old);
        assert_eq!(fs::read_dir(&root.path).unwrap().count(), 2);
        let refreshed = root.capture(None).unwrap();
        write::publish(&root, &dir, &refreshed, None, b"valid").unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"valid");
        assert_eq!(fs::read_dir(&root.path).unwrap().count(), 2);
    }
}

#[test]
fn published_inputs_are_reopened_before_commit() {
    for fault in ["source", "dependency", "root"] {
        let fixture = Fixture::new();
        let study = fixture.0.join("Study");
        fixture.package("Study", "Root", &[("Lib", "lib")]);
        fixture.package("Study/lib", "Lib", &[]);
        fixture.put("Study/lib/Datum.lath", "define a : ℕ = 0\n");
        fixture.put("Study/A.lath", "define b : ℕ = 0\n");
        fixture.put("Study/lath.lock", "old");
        let root = Root::open(&study).unwrap();
        let dir = write::exclusive(&root).unwrap();
        let prior = root.capture(None).unwrap();
        let result = write::publish_with_sync(&root, &dir, &prior, None, b"new", |d| {
            match fault {
                "source" => {
                    fs::copy(study.join("A.lath"), study.join("other"))?;
                    fs::rename(study.join("other"), study.join("A.lath"))?;
                }
                "dependency" => fixture.put("Study/lib/data.bin", "changed"),
                _ => {
                    fs::rename(&study, fixture.0.join("moved"))?;
                    fixture.put("Study/lath.lock", "another writer");
                }
            }
            d.sync_all()
        });
        assert!(result.is_err());
        let path = if fault == "root" {
            assert_eq!(
                fs::read(study.join("lath.lock")).unwrap(),
                b"another writer"
            );
            fixture.0.join("moved/lath.lock")
        } else {
            study.join("lath.lock")
        };
        assert_eq!(fs::read(path).unwrap(), b"old");
    }
}

#[test]
fn rollback_preserves_concurrent_replacements() {
    for same_inode in [false, true] {
        let fixture = Fixture::new();
        fixture.package("", "Root", &[]);
        fixture.put("lath.lock", "old");
        let root = fixture.root();
        let dir = write::exclusive(&root).unwrap();
        let prior = root.capture(None).unwrap();
        let result = write::publish_with_sync(&root, &dir, &prior, None, b"new", |d| {
            if same_inode {
                fixture.put("lath.lock", "edited");
            } else {
                fixture.put("other", "new");
                fs::rename(root.path.join("other"), root.path.join("lath.lock"))?;
            }
            d.sync_all()
        });
        let message = result.unwrap_err().message;
        assert!(message.starts_with("package.recovery: inspect retained lock "));
        let backup = message.split_whitespace().last().unwrap();
        assert_eq!(fs::read(root.path.join(backup)).unwrap(), b"old");
        let expected = if same_inode { "edited" } else { "new" };
        assert_eq!(
            fs::read_to_string(root.path.join("lath.lock")).unwrap(),
            expected
        );
    }
}

#[test]
fn publication_budget_includes_replacement_bytes() {
    const LIMIT: usize = 128 * 1024 * 1024;
    let fixture = Fixture::new();
    let root = fixture.root();
    let dir = write::exclusive(&root).unwrap();
    let mut initial = root.capture(Some(INITIAL)).unwrap();
    assert_eq!(initial.content, INITIAL.len());
    initial.content = LIMIT - 2;
    assert_eq!(initial.projected(2).unwrap(), LIMIT);
    let err = write::publish(&root, &dir, &initial, Some(INITIAL), b"abc").unwrap_err();
    assert!(err.message.starts_with("package.limit:"));
    assert_eq!(fs::read_dir(&root.path).unwrap().count(), 0);
    fixture.package("", "Root", &[]);
    fixture.put("lath.lock", "old");
    let mut prior = root.capture(None).unwrap();
    prior.content = LIMIT - 1;
    assert_eq!(prior.projected(4).unwrap(), LIMIT);
    assert_eq!(prior.projected(2).unwrap(), LIMIT - 2);
    let err = write::publish(&root, &dir, &prior, None, b"12345").unwrap_err();
    assert!(err.message.starts_with("package.limit:"));
    assert_eq!(fs::read(root.path.join("lath.lock")).unwrap(), b"old");
}

#[test]
fn configured_inputs_cannot_escape_the_inventory() {
    let fixture = Fixture::new();
    fixture.put(".git/test.json", "data");
    fixture.put(".git/refs.bib", "data");
    for field in [
        "[test]\ncases=[\".git/test.json\"]",
        "[paper]\nbibliography=\".git/refs.bib\"",
        "[test]\ncases=[\"lath.lock\"]",
    ] {
        fixture.put(
            "lath.toml",
            &format!("{}{field}\n", std::str::from_utf8(INITIAL).unwrap()),
        );
        assert!(fixture
            .link()
            .unwrap_err()
            .message
            .starts_with("package.unsafe_path:"));
    }
}

#[test]
fn stale_inputs_block_publication() {
    let fixture = Fixture::new();
    fixture.package("", "Root", &[("Dep", "dep")]);
    fixture.package("dep", "Dep", &[]);
    fixture.put("lath.lock", "old");
    let root = fixture.root();
    let directory = write::exclusive(&root).unwrap();
    let capture = root.capture(None).unwrap();
    fixture.put("dep/new.bin", "new dependency file");
    assert!(write::publish(&root, &directory, &capture, None, b"new").is_err());
    assert_eq!(fs::read(root.path.join("lath.lock")).unwrap(), b"old");
    let capture = root.capture(None).unwrap();
    fixture.put("lath.lock", "concurrent");
    assert!(write::publish(&root, &directory, &capture, None, b"new").is_err());
    assert_eq!(
        fs::read(root.path.join("lath.lock")).unwrap(),
        b"concurrent"
    );
    assert_eq!(fs::read_dir(&root.path).unwrap().count(), 3);
}

#[test]
fn same_bytes_replaced_inputs_are_detected() {
    let fixture = Fixture::new();
    fixture.package("", "Root", &[]);
    fixture.put("A.lath", "define a : ℕ = 0\n");
    let root = fixture.root();
    for file in ["A.lath", "lath.toml"] {
        let capture = root.capture(None).unwrap();
        let target = root.path.join(file);
        let other = root.path.join("copy");
        fs::copy(&target, &other).unwrap();
        fs::rename(other, target).unwrap();
        let err = root.recheck(None, &capture).unwrap_err();
        assert!(err.message.starts_with("package.changed:"));
    }
}

#[test]
fn qualified_and_local_imports_are_distinct() {
    let fixture = Fixture::new();
    fixture.package("", "Study", &[("Order", "dep")]);
    fixture.package("dep", "Order", &[("Hidden", "other")]);
    fixture.package("dep/other", "Hidden", &[]);
    fixture.put("dep/other/A.lath", "define seed : ℕ = 1\n");
    fixture.put("dep/Base.lath", "import Hidden.A\ndefine x : ℕ = seed\n");
    fixture.put("Base.lath", "define x : ℕ = 0\n");
    fixture.put(
        "Use.lath",
        "import Base\nimport Order.Base\ndefine y : ℕ = Base.x + Order.Base.x\n",
    );
    let graph = fixture.link().unwrap();
    assert_eq!(
        graph["order"],
        json!(["Hidden.A", "Order.Base", "Study.Base", "Study.Use"])
    );
    assert_eq!(
        graph["modules"][3]["declarations"][0]["closure"],
        json!(["Hidden.A.seed", "Order.Base.x", "Study.Base.x"])
    );
    for (file, source, code) in [
        (
            "Use.lath",
            "import Base\nimport Order.Base\ndefine y : ℕ = x\n",
            "module.ambiguous",
        ),
        (
            "Use.lath",
            "import Hidden.A\ndefine y : ℕ = seed\n",
            "module.missing",
        ),
        (
            "Use.lath",
            "import Order.Base\ndefine y : ℕ = Order.Base.x\n",
            "",
        ),
        ("Order/Base.lath", "define z : ℕ = 2\n", "module.ambiguous"),
    ] {
        fixture.put(file, source);
        let result = fixture.link();
        if code.is_empty() {
            result.unwrap();
        } else {
            assert!(result.unwrap_err().message.starts_with(code));
        }
    }
}

#[test]
fn diamond_paths_require_identical_packages() {
    let fixture = Fixture::new();
    fixture.package("", "Root", &[("Right", "r"), ("Left", "l")]);
    for (path, package) in [("r", "Right"), ("l", "Left")] {
        fixture.package(path, package, &[("Base", "b")]);
        fixture.package(&format!("{path}/b"), "Base", &[]);
        fixture.put(&format!("{path}/b/data"), "same");
    }
    let graph = fixture.link().unwrap();
    assert_eq!(graph["lock"]["packages"][0]["paths"], json!(["l/b", "r/b"]));
    fixture.put("r/b/data", "different");
    assert!(fixture
        .link()
        .unwrap_err()
        .message
        .starts_with("package.conflict:"));
    fixture.package("", "Root", &[("Right", "r"), ("Base", "r/b")]);
    assert!(fixture.link().is_err());
}

#[test]
fn unsafe_entries_are_never_opened() {
    let fixture = Fixture::new();
    fixture.package("", "Root", &[]);
    let path = fixture.0.join("data");
    let _socket = UnixListener::bind(&path).unwrap();
    assert!(fixture.link().is_err());
    fs::remove_file(&path).unwrap();
    symlink("/dev/null", &path).unwrap();
    assert!(fixture.link().is_err());
    fs::remove_file(&path).unwrap();
    fs::hard_link(fixture.0.join("lath.toml"), &path).unwrap();
    assert!(fixture.link().is_err());
    fs::remove_file(&path).unwrap();
    fixture.put("A.lath", "define a : ℕ = 1\n");
    fixture.put("a.lath", "define b : ℕ = 0\n");
    assert!(fixture.link().is_err());
}

#[test]
fn edit_withdraws_a_failed_link_diagnostic() {
    let fixture = Fixture::new();
    fixture.package("", "Root", &[]);
    fixture.put("Result.lath", "define broken : ℕ = missing\n");
    let root = fixture.root();
    let capture = root.capture(None).unwrap();
    let pins = package_environment::pins().unwrap();
    let lock = capture.lock(&pins, true).unwrap();
    fs::write(fixture.0.join("lath.lock"), lock.bytes).unwrap();
    let check = |edit| {
        project_with(&fixture.0, None, None, false, || {
            if edit {
                fixture.put("Result.lath", "define corrected : ℕ = 0\n");
            }
            Ok(())
        })
    };
    let original = check(false).unwrap_err();
    assert!(original.message.starts_with("module."), "{original:?}");
    let changed = check(true).unwrap_err();
    assert_eq!(changed.message, "package.changed: project inputs");
    let fresh = check(false).unwrap();
    assert_eq!(fresh["proofState"], "unchecked");
    assert_eq!(
        fresh["revisions"]["Result.lath"],
        sha256("define corrected : ℕ = 0\n".as_bytes())
    );
}
