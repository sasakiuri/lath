//! Exercise the same locked exchange and rollback paths as the service.
//! These controls inject I/O faults, never serialized proof authorizations.
use super::*;
use std::fs;
use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};
use std::sync::{
    atomic::{AtomicU64, Ordering},
    Barrier,
};

const SOURCE: &str = "-- λ\r\nlemma keep\r\n  let x : ℕ\r\n  show x = x\r\nproof\r\n  by ?gap -- preserve α\r\nend\r\n";
const NEXT: &str = "-- λ\r\nlemma keep\r\n  let x : ℕ\r\n  show x = x\r\nproof\r\n  by reflexivity -- preserve α\r\nend\r\n";

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("lath-repair-{}-{id}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let root = Self(path);
        fs::create_dir(root.0.join("Src")).unwrap();
        fs::write(root.path(), SOURCE).unwrap();
        root
    }

    fn path(&self) -> PathBuf {
        self.0.join("Src/Proof.lath")
    }

    fn open(&self) -> Capture {
        Capture::open(&self.path(), None, None).unwrap().0
    }

    fn intact(&self, inode: u64) {
        assert_eq!(fs::metadata(self.path()).unwrap().ino(), inode);
        assert_eq!(fs::read(self.path()).unwrap(), SOURCE.as_bytes());
        assert_eq!(
            fs::read_dir(self.path().parent().unwrap()).unwrap().count(),
            1
        );
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn submit(capture: Capture, next: &str) -> Result<Value, Error> {
    capture.commit(next, || Ok(()), File::write_all, File::sync_all)
}

#[test]
fn preserves_bytes_and_mode() {
    let fixture = Fixture::new();
    let path = fixture.path();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o640)).unwrap();
    let previous = fs::metadata(&path).unwrap();
    let capture = fixture.open();
    assert!(capture.links(NEXT).unwrap().is_none());
    let receipt = capture.receipt.clone();
    let next = submit(capture, NEXT).unwrap();
    let now = fs::metadata(&path).unwrap();
    assert_ne!(previous.ino(), now.ino());
    assert_eq!(
        (previous.uid(), previous.gid(), previous.mode()),
        (now.uid(), now.gid(), now.mode())
    );
    assert_eq!(fs::read(&path).unwrap(), NEXT.as_bytes());
    assert_ne!(receipt["snapshot"], next["snapshot"]);
    assert_eq!(next, input(&path, None, None).unwrap().2);
    let again = submit(fixture.open(), NEXT).unwrap();
    assert_eq!(again, next);
    assert_eq!(fs::metadata(&path).unwrap().ino(), now.ino());
    assert_eq!(fs::read_dir(path.parent().unwrap()).unwrap().count(), 1);
}

#[test]
fn rejects_stale_identity_and_aliases() {
    for fault in [
        "same bytes",
        "hard link",
        "symlink",
        "parent",
        "in-place",
        "mode",
        "metadata",
    ] {
        let fixture = Fixture::new();
        let path = fixture.path();
        let other = fixture.0.join("other");
        let capture = fixture.open();
        match fault {
            "same bytes" => {
                fs::write(&other, SOURCE).unwrap();
                fs::rename(&other, &path).unwrap();
            }
            "hard link" => fs::hard_link(&path, &other).unwrap(),
            "symlink" => {
                fs::rename(&path, &other).unwrap();
                symlink(&other, &path).unwrap();
            }
            "parent" => {
                fs::rename(path.parent().unwrap(), &other).unwrap();
                fs::create_dir(path.parent().unwrap()).unwrap();
                fs::rename(other.join("Proof.lath"), &path).unwrap();
            }
            "in-place" => {
                fs::write(&path, "different").unwrap();
                fs::write(&path, SOURCE).unwrap();
            }
            "mode" => fs::set_permissions(&path, fs::Permissions::from_mode(0o444)).unwrap(),
            _ => fs::write(fixture.0.join("LATH.LOCK"), "orphan").unwrap(),
        }
        let inode = fs::symlink_metadata(&path).unwrap().ino();
        let problem = submit(capture, NEXT).unwrap_err();
        assert!(
            problem.message.starts_with("edit.conflict:"),
            "{fault}: {problem:?}"
        );
        assert_eq!(fs::symlink_metadata(&path).unwrap().ino(), inode);
        assert_eq!(fs::read(&path).unwrap(), SOURCE.as_bytes());
        if matches!(fault, "hard link" | "symlink" | "mode" | "metadata") {
            assert!(Capture::open(&path, None, None).is_err());
        }
    }
    // Inject substitution exactly between the final identity check and
    // renameat2. Preserve the displaced entry, including a dangling link.
    for swap_stage in [true, false] {
        let fixture = Fixture::new();
        let parent = Root::open(fixture.path().parent().unwrap()).unwrap();
        let directory = storage::lock(&parent).unwrap();
        let path = fixture.path();
        let old = Bound::open(&path).unwrap();
        let staged = Staged::create(&parent, &old, NEXT.as_bytes(), File::write_all).unwrap();
        let changed = if swap_stage {
            staged.path.clone()
        } else {
            path.clone()
        };
        fs::rename(&changed, fixture.0.join("saved")).unwrap();
        symlink("missing", &changed).unwrap();
        let err = staged.install(&directory, &path, &old).unwrap_err();
        assert!(err.message.starts_with("edit.conflict:"), "{err:?}");
        drop(staged);
        assert_eq!(fs::read_link(changed).unwrap(), Path::new("missing"));
        if swap_stage {
            assert_eq!(fs::read_to_string(&path).unwrap(), SOURCE);
        } else {
            assert_eq!(fs::read_to_string(fixture.0.join("saved")).unwrap(), SOURCE);
        }
    }
}

#[test]
fn serializes_concurrent_writers() {
    let fixture = Fixture::new();
    let count = 4;
    // All writers capture the original independently before any publication.
    let inputs = (0..count).map(|_| fixture.open()).collect::<Vec<_>>();
    let barrier = Barrier::new(count);
    let results = std::thread::scope(|scope| {
        let writers = inputs
            .into_iter()
            .enumerate()
            .map(|(i, capture)| {
                let gate = &barrier;
                scope.spawn(move || {
                    let text =
                        NEXT.replace("reflexivity", &format!("reflexivity{}", " ".repeat(i)));
                    gate.wait();
                    (submit(capture, &text), text)
                })
            })
            .collect::<Vec<_>>();
        writers
            .into_iter()
            .map(|w| w.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut winner = None;
    for (result, text) in results {
        match result {
            Ok(_) => assert!(winner.replace(text).is_none()),
            Err(e) => assert!(e.message.starts_with("edit.conflict:"), "{e:?}"),
        }
    }
    assert_eq!(fs::read_to_string(fixture.path()).unwrap(), winner.unwrap());
    let gate = File::open(fixture.path().parent().unwrap()).unwrap();
    gate.lock().unwrap();
    assert!(submit(fixture.open(), SOURCE)
        .unwrap_err()
        .message
        .starts_with("edit.conflict:"));
}

#[cfg(feature = "qualification")]
#[test]
fn rechecks_project_dependencies() {
    let fixture = Fixture::new();
    let lib = fixture.0.join("lib");
    fs::create_dir(&lib).unwrap();
    let manifest = "schema=1\n[package]\nname='Study'\nversion='1.0.0'\n";
    fs::write(
        fixture.0.join("lath.toml"),
        format!("{manifest}[dependencies]\nBase={{path='lib',version='1.0.0'}}\n"),
    )
    .unwrap();
    fs::write(lib.join("lath.toml"), manifest.replace("Study", "Base")).unwrap();
    let member = lib.join("Unit.lath");
    let src = "define a : ℕ = 1\n";
    fs::write(&member, src).unwrap();
    for (name, n) in [("Left", 2), ("Right", 3)] {
        let dir = fixture.0.join(name);
        fs::create_dir(&dir).unwrap();
        fs::write(
            dir.join("Helper.lath"),
            format!("define helper : ℕ = {n}\n"),
        )
        .unwrap();
    }
    let prior = Root::open(&fixture.0).unwrap().capture(None).unwrap();
    let pins = crate::package_environment::pins().unwrap();
    let lock = prior.lock(&pins, true).unwrap().bytes;
    fs::write(fixture.0.join("lath.lock"), &lock).unwrap();
    let inode = fs::metadata(fixture.path()).unwrap().ino();
    let (capture, _, unit, receipt) =
        Capture::open(&fixture.path(), Some(&fixture.0), Some(64)).unwrap();
    assert_eq!(unit, "Src/Proof.lath");
    assert_eq!(receipt["mode"], "project");
    // Exchange two directories without touching their contained file stamps.
    // A transient replacement can disappear before the next root recheck.
    // A receipt for the pinned graph must never use the temporary graph.
    let exchange = || {
        write::exchange(
            &capture.root.directory,
            Path::new("Left"),
            Path::new("Right"),
        )
        .unwrap()
    };
    exchange();
    let other = capture.root.capture(None).unwrap();
    let transient = input::locked(&capture.config, &other, Some((&unit, SOURCE))).unwrap();
    let frozen = input::locked(
        &capture.config,
        capture.project.as_ref().unwrap(),
        Some((&unit, SOURCE)),
    )
    .unwrap();
    assert_eq!(frozen, receipt);
    for key in ["revisions", "inputs", "snapshot"] {
        assert_ne!(transient[key], receipt[key]);
    }
    for key in ["manifestSha256", "lockSha256"] {
        assert_eq!(transient[key], receipt[key]);
    }
    assert!(capture.inputs().is_err());
    exchange();
    capture.recheck().unwrap();
    assert_eq!(capture.links(NEXT).unwrap().unwrap()["complete"], true);
    assert!(capture.links(&format!("import Absent\n{NEXT}")).is_err());
    let mut reached = false;
    let mut checks = 0;
    let result = capture.commit(
        NEXT,
        || {
            checks += 1;
            if checks == 3 {
                // Identical content, different inode after the first
                // post-publication recheck. The final one must catch it.
                fs::write(lib.join("new"), src).map_err(failure)?;
                fs::rename(lib.join("new"), &member).map_err(failure)?;
            }
            Ok(())
        },
        File::write_all,
        |directory| {
            reached = true;
            assert_eq!(fs::read_to_string(fixture.path())?, NEXT);
            let outside = File::open(&lib)?;
            assert!(matches!(
                outside.try_lock(),
                Err(fs::TryLockError::WouldBlock)
            ));
            directory.sync_all()
        },
    );
    assert!(reached, "{result:?}");
    assert_eq!(checks, 3);
    assert!(result.unwrap_err().message.starts_with("edit.conflict:"));
    fixture.intact(inode);
    assert_eq!(fs::read(fixture.0.join("lath.lock")).unwrap(), lock);
    assert_eq!(fs::read_to_string(&member).unwrap(), src);
}

#[test]
fn rolls_back_on_failure_or_revocation() {
    let fixture = Fixture::new();
    let inode = fs::metadata(fixture.path()).unwrap().ino();
    for moment in 1..=4 {
        let mut calls = 0;
        let problem = fixture
            .open()
            .commit(
                NEXT,
                || {
                    calls += 1;
                    if calls == moment {
                        if moment >= 3 {
                            assert_eq!(fs::read_to_string(fixture.path()).unwrap(), NEXT);
                        }
                        Err(error("edit.cancelled", "revoked audit"))
                    } else {
                        Ok(())
                    }
                },
                File::write_all,
                File::sync_all,
            )
            .unwrap_err();
        assert!(problem.message.starts_with("edit.cancelled:"));
        assert_eq!(calls, moment);
        fixture.intact(inode);
    }
    let partial = fixture
        .open()
        .commit(
            NEXT,
            || Ok(()),
            |file, bytes| {
                file.write_all(&bytes[..17])?;
                Err(io::Error::other("injected short write"))
            },
            File::sync_all,
        )
        .unwrap_err();
    assert!(partial.message.starts_with("edit.write:"));
    fixture.intact(inode);
    let sync = fixture
        .open()
        .commit(
            NEXT,
            || Ok(()),
            File::write_all,
            |_| {
                assert_eq!(fs::read_to_string(fixture.path())?, NEXT);
                Err(io::Error::other("injected directory sync failure"))
            },
        )
        .unwrap_err();
    assert!(sync.message.starts_with("edit.write:"));
    fixture.intact(inode);

    // Never clobber an uncooperative writer who replaces the published name.
    let recovery = fixture
        .open()
        .commit(
            NEXT,
            || Ok(()),
            File::write_all,
            |_| {
                fs::write(fixture.0.join("external"), "external edit")?;
                fs::rename(fixture.0.join("external"), fixture.path())?;
                Err(io::Error::other("concurrent replacement"))
            },
        )
        .unwrap_err();
    assert!(recovery.message.starts_with("edit.recovery:"));
    assert_eq!(fs::read_to_string(fixture.path()).unwrap(), "external edit");
    let backup = fs::read_dir(fixture.path().parent().unwrap())
        .unwrap()
        .flatten()
        .find(|e| e.metadata().unwrap().ino() == inode)
        .unwrap();
    assert_eq!(fs::read(backup.path()).unwrap(), SOURCE.as_bytes());
    assert!(recovery
        .message
        .contains(backup.file_name().to_str().unwrap()));
}
