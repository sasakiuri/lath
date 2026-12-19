"""Compare two raw Linux installs from isolated offline source and Cargo roots."""

import argparse
from contextlib import contextmanager
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import shutil
from stat import S_IMODE, S_ISREG
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory, gettempdir
import tomllib


ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from tools import install


def command(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd)


def revision():
    return command("git", "rev-parse", "--verify", "HEAD^{commit}").decode().strip()


class Records:
    """Keep the public replay outside both temporary installations, even on failure."""

    def __init__(self, root):
        self.root = root
        self.sums = {}

    def __enter__(self):
        self.root.mkdir()
        return self

    def save(self, name, data):
        path = self.root / name
        with path.open("xb") as stream:
            stream.write(data)
        self.sums[name] = sha256(data).hexdigest()

    def save_json(self, name, value):
        self.save(name, (json.dumps(value, sort_keys=True, indent=2) + "\n").encode())

    def capture(self, name, args, *, cwd, env, timeout, expected=0, data=b"", trace=None,
                umask=-1):
        """Save bytes before interpreting exit codes, syscalls, JSON or proof results."""
        (self.root / name).mkdir(parents=True)
        self.save_json(f"{name}/request.json", {
            "argv": list(map(str, args)), "cwd": str(cwd), "env": env, "umask": umask,
            "expectedExit": expected, "timeoutSeconds": timeout,
        })
        self.save(f"{name}/stdin", data)
        try:
            proc = subprocess.run(args, cwd=cwd, env=env, input=data, capture_output=True,
                                  timeout=timeout, umask=umask)
        except subprocess.TimeoutExpired as error:
            self.save(f"{name}/stdout", error.stdout or b"")
            self.save(f"{name}/stderr", error.stderr or b"")
            self.save_json(f"{name}/outcome.json", {"timeout": True})
            raise
        except OSError as error:
            self.save_json(f"{name}/outcome.json", {"launchError": str(error)})
            raise
        else:
            self.save(f"{name}/stdout", proc.stdout)
            self.save(f"{name}/stderr", proc.stderr)
            self.save_json(f"{name}/outcome.json", {"returncode": proc.returncode})
            return proc
        finally:
            if trace is not None and trace.exists():
                self.save(f"{name}/trace", trace.read_bytes())

    def __exit__(self, *exc):
        # A checksum list also covers incomplete runs. It is never a pass verdict.
        with (self.root / "SHA256SUMS").open("x") as out:
            for name, digest in sorted(self.sums.items()):
                out.write(f"{digest}  {name}\n")
        actual = {}
        for path in self.root.rglob("*"):
            if path.is_symlink() or not (path.is_file() or path.is_dir()):
                raise ValueError(f"Unexpected replay object {path}")
            if path.is_file() and path != self.root / "SHA256SUMS":
                actual[path.relative_to(self.root).as_posix()] = install.digest(path)
        if actual != self.sums:
            raise ValueError("Missing, changed or unexpected replay files")


def materialize(source, rev):
    """Start from the recorded tree. No working files, Git metadata or build cache."""
    source.mkdir()
    payload = command("git", "archive", "--format=tar", rev)
    files = {}
    with tarfile.open(fileobj=io.BytesIO(payload), mode="r:") as archive:
        for member in archive:
            if member.isdir():
                continue
            rel = Path(member.name)
            if (not member.isfile() or rel.is_absolute() or ".." in rel.parts
                    or str(rel) != member.name or member.name in files
                    or rel.parts[0] in (".cargo", ".lake", "target")):
                raise ValueError(f"Unexpected source member {member.name}")
            path = source / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            data = archive.extractfile(member).read()
            with path.open("xb") as out:
                out.write(data)
            files[member.name] = sha256(data).hexdigest()
    if set(files) != set(command("git", "ls-tree", "-rz", "--name-only", rev).decode().split("\0")[:-1]):
        raise ValueError("Incomplete source tree")
    return files


def provision(source, cargo):
    """Copy locked crate archives, index data, authenticated imports and notices."""
    cache = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry"
    roots = list((cache / "cache").glob("index.crates.io-*"))
    if len(roots) != 1:
        raise ValueError("Supply one provisioned crates.io sparse registry")
    registry = roots[0]
    shutil.copytree(cache / "index" / registry.name, cargo / "registry/index" / registry.name)
    crates = {}
    for pkg in tomllib.loads((source / "Cargo.lock").read_text())["package"]:
        if "source" not in pkg:
            continue
        if pkg["source"] != "registry+https://github.com/rust-lang/crates.io-index":
            raise ValueError("Unreviewed Cargo registry")
        name = f'{pkg["name"]}-{pkg["version"]}.crate'
        if Path(name).name != name or name in crates:
            raise ValueError("Invalid or duplicate crate archive")
        install.copy(registry / name, cargo / "registry/cache" / registry.name / name,
                     expected=pkg["checksum"])
        crates[name] = pkg["checksum"]
    for row in (source / install.PINS).read_text().splitlines():
        pin, name = row.split("  ", 1)
        if name.startswith(".lake/"):
            if ".." in Path(name).parts or Path(name).as_posix() != name:
                raise ValueError("Invalid Lake object path")
            install.copy(ROOT / name, source / name, expected=pin)
    notices = {}
    for pkg in json.loads((source / "lake-manifest.json").read_bytes())["packages"]:
        name = pkg["name"]
        if not name.isascii() or not name.isalnum() or name in notices:
            raise ValueError("Invalid or duplicate Lake package")
        base = Path(".lake/packages") / name
        checkout = ROOT / base
        if command("git", "rev-parse", "HEAD", cwd=checkout).decode().strip() != pkg["rev"]:
            raise ValueError(f"Unexpected Lake revision for {name}")
        data = command("git", "cat-file", "blob", pkg["rev"] + ":LICENSE", cwd=checkout)
        pin = sha256(data).hexdigest()
        install.copy(checkout / "LICENSE", source / base / "LICENSE", expected=pin)
        notices[name] = pin
    return {"crateArchives": crates, "lakeNotices": notices}


def inventory(prefix):
    """Include every byte, mode and directory. Normalize no executable content."""
    files = {}
    for path in sorted(prefix.rglob("*")):
        if path.is_symlink() or not (path.is_file() or path.is_dir()):
            raise ValueError(f"Unexpected installation object {path}")
        name = path.relative_to(prefix).as_posix()
        info = path.stat()
        record = {"mode": S_IMODE(info.st_mode)}
        if path.is_file():
            if info.st_nlink != 1:
                raise ValueError(f"Unexpected file alias {path}")
            record.update(size=info.st_size, sha256=install.digest(path))
        files[name] = record
    sums = "".join(f'{record["sha256"]}  {name}\n' for name, record in files.items()
                   if name != "SHA256SUMS" and "sha256" in record)
    if not sums or (prefix / "SHA256SUMS").read_bytes() != sums.encode():
        raise ValueError("Missing or changed installed files")
    return files


def build_environment(base, cargo):
    home = base / "home"
    home.mkdir()
    rust = Path(command("rustc", "--print", "sysroot").decode().strip()) / "bin"
    lean = Path(shutil.which("lean")).resolve(strict=True).parent
    tools = {name: install.digest(path.resolve(strict=True)) for name, path in (
        ("rustc", rust / "rustc"), ("cargo", rust / "cargo"), ("lean", lean / "lean"),
        ("python", Path(sys.executable)), ("cc", Path("/usr/bin/cc")), ("ld", Path("/usr/bin/ld")))}
    env = {"HOME": str(home), "CARGO_HOME": str(cargo), "CARGO_NET_OFFLINE": "true",
           "CARGO_BUILD_JOBS": "1", "CARGO_INCREMENTAL": "0", "LC_ALL": "C.UTF-8",
           "PATH": os.pathsep.join([str(rust), str(lean), "/usr/bin", "/bin"])}
    return tools, env


def linux_profile():
    """Identify the local runtime and paper tools, including the TeX format."""
    libs = ("libgcc_s.so.1", "libc.so.6", "ld-linux-x86-64.so.2", "libpthread.so.0",
            "libdl.so.2", "libm.so.6", "librt.so.1")
    tools = ("pdflatex", "pdftotext", "kpsewhich", "strace")
    tex = ("article.cls", "cmap.sty", "fontenc.sty", "lmodern.sty", "amsmath.sty",
           "amssymb.sty", "amsfonts.sty", "pdflatex.fmt")
    paths = {name: Path("/lib/x86_64-linux-gnu") / name for name in libs}
    for name in tools:
        found = shutil.which(name)
        if not found:
            raise ValueError(f"Missing walkthrough tool {name}")
        paths[name] = Path(found)
    for name in tex:
        path = command("kpsewhich", "-engine=pdftex", "-progname=pdflatex", name)
        paths[name] = Path(path.decode().strip())
    return {name: install.digest(path.resolve(strict=True)) for name, path in paths.items()}


def check_recipe(source, tools, profile, dependencies):
    lock = json.loads((source / "docs/release/linux-build.json").read_bytes())
    if lock.get("version") != 1 or lock.get("tools") != tools:
        raise ValueError("Unrecognized build toolchain")
    if lock.get("profile") != profile or lock.get("dependencies") != dependencies:
        raise ValueError("System libraries, paper tools or dependencies changed")
    for name in ("rust-toolchain.toml", "lean-toolchain", "Cargo.lock", "lake-manifest.json",
                 "lakefile.toml", install.PINS, "tools/install.py"):
        if install.digest(source / name) != lock["files"][name]:
            raise ValueError(f"Changed build input {name}")
    return lock


@contextmanager
def rebuild(rev, label, records):
    with TemporaryDirectory(prefix=f"lath-{label}-") as temp:
        base = Path(temp)
        source, cargo, prefix = base / "source", base / "cargo", base / "install"
        sources = materialize(source, rev)
        dependencies = provision(source, cargo)
        tools, env = build_environment(base, cargo)
        profile = linux_profile()
        lock = check_recipe(source, tools, profile, dependencies)
        proc = records.capture(f"{label}/install",
                               [sys.executable, "tools/install.py", "--prefix", prefix],
                               cwd=source, env=env, timeout=1800, umask=0o022)
        for stream in (proc.stderr, proc.stdout):
            sys.stderr.buffer.write(stream)
        proc.check_returncode()
        files = inventory(prefix)
        for name in ("bin/lath", "SHA256SUMS"):
            if files[name]["sha256"] != lock["artifacts"][name]:
                raise ValueError(f"Unexpected build output {name}: {files[name]['sha256']}")
        if any(os.fsencode(path) in (prefix / "bin/lath").read_bytes() for path in (base, ROOT)):
            raise ValueError("Local path in distribution host")
        print(label, "source", rev, "host", files["bin/lath"]["sha256"],
              "manifest", files["SHA256SUMS"]["sha256"], file=sys.stderr, flush=True)
        yield prefix, {"sourceCommit": rev, "sources": sources, "dependencies": dependencies,
                       "tools": tools, "profile": profile, "installed": files}
        if inventory(prefix) != files or linux_profile() != profile:
            raise ValueError("Installation changed during the walkthrough")


def compare(first, second):
    if first != second:
        raise ValueError("Clean build inventories differ")


@contextmanager
def installation_slot():
    """Serialize Linux qualification installs sharing the same temporary root and user."""
    import fcntl

    path = Path(gettempdir()) / f"lath-qualification-{os.getuid()}.lock"
    fd = os.open(path, os.O_RDONLY | os.O_CREAT | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK,
                 0o600)
    try:
        info = os.fstat(fd)
        if not S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_nlink != 1:
            raise ValueError("Unexpected installation lock")
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError("Another qualification installation is using this temporary root") from exc
        # Leave the inode in place. Unlinking it can split two contenders across locks.
        yield path.parent
    finally:
        os.close(fd)


def run(folder, exercise=None):
    rev = revision()
    first = None
    with installation_slot(), Records(folder) as records:
        records.save_json("run.json", {"sourceCommit": rev, "walkthrough": exercise is not None})
        for label in ("a", "second-path"):
            with rebuild(rev, label, records) as (prefix, report):
                records.save_json(f"{label}.json", report)
                if first is None:
                    first = report
                else:
                    compare(first, report)
                if exercise is not None:
                    exercise(prefix, records, label)
        if revision() != rev:
            raise ValueError("Source revision changed during rebuild")
    print("Two identical local builds", rev)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the two raw inventories")
    run(parser.parse_args().output)
