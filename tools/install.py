"""Build and install the offline Linux distribution from a provisioned checkout."""

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "target/distribution"
HOST = TARGET / "release/lath-preview"
RUNTIME_NOTICES = {
    "Lean-runtime.txt": "5051bf0dab6f637e3ae2158eeaf8a13e682b6432fd2ece21bfa83312dac9ecfa",
    "libuv/LICENSE": "16de0c32b265cb7d46a6d3bd614f259dd4d693a5e26b3407b04aae8d73041f0c",
    "libuv/LICENSE-extra": "262c44bd2cdba037e6d2a82fba15f5800d292bc993a6f5d6b6ea487744d02836",
    "libuv/inet-license.txt": "94c9ea5ff8756fbd01e307e0a3d44f2a0369df9d7ddc86abb278790e4a63ba0d",
    "libuv/tree-license.txt": "05504284dee75c47d712644e7b06c6c1b1ebbaee5d03dd660646716c8be3e5c3",
    "mimalloc/LICENSE": "82ade5d7d9b029044b5fbbc326207fc47c2d44ee4dd71e8a559c36d728217de9",
}
PINS = "crates/lath/package-imports.sha256"
INPUTS = (PINS, "backends/lean/Main.lean", "backends/lean/Search.lean", "lake-manifest.json",
          "lakefile.toml", "lean-toolchain", "rust-toolchain.toml", "docs/protocol.md")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def build():
    """Never replace the source-tree preview used by the comparison suites."""
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    flags = [f"--remap-path-prefix={path}={name}" for path, name in
             sorted(((ROOT, "/lath"), (cargo_home, "/cargo")), key=lambda pair: len(str(pair[0])))]
    env = dict(os.environ, CARGO_ENCODED_RUSTFLAGS="\x1f".join(flags), CARGO_INCREMENTAL="0")
    subprocess.run(["cargo", "build", "--release", "--locked", "--offline", "--features",
                    "distribution", "--bin", "lath-preview", "--target-dir", TARGET],
                   cwd=ROOT, env=env, check=True)
    host = HOST.read_bytes()
    if any(os.fsencode(p) in host for p in (ROOT, cargo_home)):
        raise ValueError("Host contains a local build path")
    print("Host SHA-256", digest(HOST), flush=True)


def copy(source, target, *, expected=None, executable=False):
    if source.is_symlink() or not source.is_file():
        raise ValueError(f"Expected a regular file at {source}")
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as src, target.open("xb") as dst:
        shutil.copyfileobj(src, dst, 1024 * 1024)
    target.chmod(0o755 if executable else 0o644)
    if expected and digest(target) != expected:
        raise ValueError(f"Changed artifact {source}")


def notices(target, lean):
    copy(ROOT / "LICENSE", target / "Lath/LICENSE")
    for name in ("LICENSE", "LICENSES"):
        copy(lean / name, target / "Lean" / name)
    for name, pin in RUNTIME_NOTICES.items():
        copy(ROOT / "docs/licenses" / name, target / name, expected=pin)
    for pkg in json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]:
        name = pkg["name"]
        if not name.isascii() or not name.isalnum():
            raise ValueError("Invalid Lake package")
        copy(ROOT / ".lake/packages" / name / "LICENSE", target / name / "LICENSE")
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], cwd=ROOT, text=True).strip()
    rust = Path(sysroot) / "share/doc/rust"
    copy(rust / "COPYRIGHT-library.html", target / "Rust/COPYRIGHT-library.html")
    for item in sorted((rust / "licenses").iterdir()):
        copy(item, target / "Rust/licenses" / item.name)
    metadata = subprocess.check_output(["cargo", "metadata", "--locked", "--offline",
                                        "--format-version", "1"], cwd=ROOT)
    for package in json.loads(metadata)["packages"]:
        if package["source"] is None:
            continue
        folder = Path(package["manifest_path"]).parent
        destination = target / "crates" / (package["name"] + "-" + package["version"])
        files = [p for p in folder.iterdir() if p.name.upper().startswith(
            ("COPYING", "LICENSE", "NOTICE", "COPYRIGHT"))]
        if not files:
            raise ValueError(f"No notices for {folder.name}")
        for path in files:
            copy(path, destination / path.name)


def stage(prefix, lean):
    host = prefix / "bin/lath"
    root = prefix / "lib/lath"
    copy(HOST, host, expected=digest(HOST), executable=True)
    for name in INPUTS:
        copy(ROOT / name, root / name)
    for row in (root / PINS).read_text(encoding="utf-8").splitlines():
        expected, name = row.split("  ", 1)
        rel = Path(name)
        if rel.is_absolute() or ".." in rel.parts or rel.as_posix() != name:
            raise ValueError("Invalid backend path")
        base = ROOT if name.startswith(".lake/") else lean
        copy(base / rel, root / rel, expected=expected, executable=name == "bin/lean")
    notices(prefix / "share/licenses", lean)
    # Verify the staged tree before publication. Use no development search paths.
    result = subprocess.run([host, "doctor", "--json"], cwd=prefix, env={"PATH": ""},
                            check=True, capture_output=True, timeout=300)
    reply = json.loads(result.stdout)
    if (reply["exitCode"] != 0 or reply["result"]["state"] != "ready"
            or reply["result"]["environment"]["compiler"]["sha256"] != digest(host)
            or reply["result"]["backend"]["trustLevel"] != 0):
        raise ValueError("Installation failed its backend check")
    records = [f"{digest(p)}  {p.relative_to(prefix)}\n" for p in sorted(prefix.rglob("*")) if p.is_file()]
    (prefix / "SHA256SUMS").write_text("".join(records), encoding="utf-8")


def publish(source, dest):
    # rename(2) alone can replace a concurrently created empty directory.
    libc = ctypes.CDLL(None, use_errno=True)
    rename = libc.renameat2
    rename.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint)
    rename.restype = ctypes.c_int
    if rename(-100, os.fsencode(source), -100, os.fsencode(dest), 1):  # AT_FDCWD, RENAME_NOREPLACE
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err), dest)


def install(prefix):
    dest = prefix.absolute()
    if not dest.name or dest.name in (".", "..") or os.path.lexists(dest):
        raise FileExistsError(f"Refusing to replace {dest}")
    dest = dest.parent.resolve(strict=True) / dest.name
    if ":" in str(dest):
        raise ValueError("Lean search paths cannot contain ':'")
    executable = shutil.which("lean")
    if not executable:
        raise ValueError("Provision the pinned Lean sysroot before installing")
    lean = Path(executable).resolve(strict=True).parents[1]
    with tempfile.TemporaryDirectory(prefix=".lath-install-", dir=dest.parent) as temp:
        staged = Path(temp) / "prefix"
        stage(staged, lean)
        publish(staged, dest)
    print("Installed", dest / "bin/lath")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--build-only", action="store_true", help="build the locked host")
    group.add_argument("--prefix", type=Path, help="install into a new directory")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        parser.error("The distribution requires Linux x86-64")
    try:
        build()
        if args.prefix is not None:
            install(args.prefix)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
