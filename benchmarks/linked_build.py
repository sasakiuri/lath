"""Add the project probe only to a disposable copy of the exact revision."""

from pathlib import Path
import subprocess

from tools import install, rebuild


APPEND = {
    "src/incremental.rs": ("7c8ce732785c64b1fad8bbc673d4ddd08489b56a58b5916f351ed80617976ed5", "session.rs"),
    "src/service.rs": ("f1c9eb944198febbd49e8a5a3602f27407baa7d50ea445c55754dbc4e1d8bb26", "units.rs"),
    "src/paper/claims.rs": ("b34f1f405deac95b201473e4e8045e239de8ee79d25b33c72fdcaca19fb2d30c", "check.rs"),
}
ADDITIONS = ("src/incremental/project.rs", "examples/linked_probe.rs")


def instrument(root):
    base = root / "crates/lath"
    inputs = root / "benchmarks/linked"
    for path, (expected, _) in APPEND.items():
        if install.digest(base / path) != expected:
            raise ValueError(f"Review the locked proof interface at {path}")
    for path in ADDITIONS:
        with (base / path).open("xb") as out:
            out.write((inputs / Path(path).name).read_bytes())
    for path, (_, name) in APPEND.items():
        with (base / path).open("ab") as out:
            out.write(b"\n" + (inputs / name).read_bytes())
    return {path: install.digest(base / path) for path in (*APPEND, *ADDITIONS)}


def build(root, commit, prefix, *, controls=False):
    rebuild.materialize(root, commit)
    hashes = instrument(root)
    runtime = prefix.resolve(strict=True) / "lib/lath"
    for path in install.INPUTS:
        if install.digest(root / path) != install.digest(runtime / path):
            raise ValueError("Changed worker or package environment")
    for entry in (root / install.PINS).read_text().splitlines():
        pin, path = entry.split("  ", 1)
        if path.startswith(".lake/"):
            if ".." in Path(path).parts or Path(path).as_posix() != path:
                raise ValueError("Unexpected object path")
            install.copy(runtime / path, root / path, expected=pin)
    compile_probe = ["cargo", "build", "--release", "--locked", "--offline", "--example",
                     "linked_probe", "--target-dir", "target"]
    subprocess.run(compile_probe, cwd=root, check=True)
    if controls:
        for command in (["fmt", "--all", "--", "--check"],
                        ["clippy", "--release", "--locked", "--offline", "--lib",
                         "--example", "linked_probe", "--", "-D", "warnings"],
                        ["test", "--release", "--locked", "--offline", "--lib", "incremental::"]):
            subprocess.run(["cargo", *command], cwd=root, check=True)
    executable = root / "target/release/examples/linked_probe"
    return executable, dict(build=compile_probe, instrumented=hashes, binarySha256=install.digest(executable))
