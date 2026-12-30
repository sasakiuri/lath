"""Resolve and hash the public parity imports without borrowing a previous fixture."""

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from threading import Timer

from tools.parity_lean import observations, unique


ROOT = Path(__file__).resolve().parents[1]
PROBE = Path("backends/lean/parity/Inventory.lean")
EXAMPLE = Path("docs/milestones/LeanParity.lean")
FLAGS = ("-DwarningAsError=true",)
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
NAMESPACES = {
    "Lean": "lean", "Init": "lean", "Std": "lean", "docs": "lath",
    "Mathlib": "mathlib", "Batteries": "batteries", "Qq": "Qq", "Aesop": "aesop",
    "Plausible": "plausible", "ProofWidgets": "proofwidgets",
    "LeanSearchClient": "LeanSearchClient", "ImportGraph": "importGraph",
}


def sha(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def query(*args, cwd=ROOT, env=None):
    return subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          text=True, check=True, timeout=180).stdout.strip()


def public_examples():
    rows = {}
    sample = (ROOT / "docs/mathlib-sample.md").read_text(encoding="utf-8")
    for n, f in re.findall(r"\| `([^`]+)` \[([A-Za-z/]+)\.lean", sample):
        unique(rows, n, ("Mathlib." + f.replace("/", "."), "thmInfo"))
    if len(rows) != 10:
        raise ValueError("Incomplete Mathlib sample")
    return rows


def imports():
    return ["Init", *re.findall(r"^import (\S+)$", (ROOT / PROBE).read_text(), re.M)]


def closure(modules, seeds):
    pending, visited = list(seeds), set()
    while pending:
        name = pending.pop()
        if name not in modules:
            raise ValueError(f"Missing import {name}")
        if name not in visited:
            visited.add(name)
            pending.extend(modules[name]["imports"])
    if visited != modules.keys():
        raise ValueError(f"Unreachable modules {sorted(modules.keys() - visited)[:2]}")


@dataclass(frozen=True)
class Context:
    env: dict
    prefix: Path
    sources: dict
    libraries: tuple
    versions: dict


def context():
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env["LEAN_NUM_THREADS"] = "1"
    prefix = Path(query("lean", "--print-prefix", env=env)).resolve(strict=True)
    pin = (ROOT / "lean-toolchain").read_text().strip()
    lean = query(prefix / "bin/lean", "--version", env=env)
    lake = query(prefix / "bin/lake", "--version", env=env)
    if (pin != "leanprover/lean4:v4.19.0" or "version 4.19.0," not in lean or
            "commit 6caaee842e94" not in lean or "5.0.0-6caaee8" not in lake):
        raise ValueError("Wrong Lean or Lake pin")
    sources = {"lean": prefix / "src/lean", "lath": ROOT}
    packages = {}
    lock = ROOT / "lake-manifest.json"
    for item in json.loads(lock.read_bytes())["packages"]:
        name, commit = item["name"], item["rev"]
        if not re.fullmatch(r"[\w-]+", name):
            raise ValueError("Invalid package name")
        base = ROOT / ".lake/packages" / name
        if (query("git", "rev-parse", "HEAD", cwd=base) != commit or
                query("git", "--no-optional-locks", "status", "--porcelain",
                      "--untracked-files=all", cwd=base)):
            raise ValueError(f"Changed dependency {name}")
        unique(packages, name, commit)
        unique(sources, name, base)
    if packages.get("mathlib") != MATHLIB:
        raise ValueError("Changed Mathlib pin")

    # Use Lake's search order, excluding every object from the current project.
    entries = query(prefix / "bin/lake", "env", "printenv", "LEAN_PATH", env=env)
    paths = [(ROOT / p).resolve() for p in entries.split(os.pathsep)]
    local = ROOT / ".lake/build/lib/lean"
    expected = {sources[k] / ".lake/build/lib/lean" for k in packages}
    if len(set(paths)) != len(paths) or set(paths) != expected | {local, prefix / "lib/lean"}:
        raise ValueError("Unexpected Lean search path")
    paths.remove(local)
    if "LATH_PARITY_LIB" in env:
        # Optional external build tree for the pinned dependencies.
        overlay = Path(env["LATH_PARITY_LIB"]).resolve(strict=True)
        if not overlay.is_dir() or overlay in paths or overlay == local:
            raise ValueError("Invalid dependency build tree")
        paths.insert(0, overlay)
    files = ("bin/lean", "bin/lake", "lib/lean/libleanshared.so", "lib/lean/libleanshared_1.so",
             "lib/lean/libInit_shared.so", "lib/lean/libLake_shared.so")
    versions = dict(toolchain=pin, lean=lean, lake=lake, lock=sha(lock), dependencies=packages,
                    runtimes={f: sha(prefix / f) for f in files}, flags=list(FLAGS), threads=1)
    return Context(env, prefix, sources, tuple(paths), versions)


def chosen_library(libraries, namespace):
    """Lean.SearchPath.findWithExt commits to the first root for the package."""
    for base in libraries:
        if (base / namespace).is_dir() or (base / (namespace + ".olean")).is_file():
            return base
    raise ValueError(f"Missing package {namespace}")


def modules(reading, sources, libraries):
    if reading.modules.keys() != reading.artifacts.keys():
        raise ValueError("Missing or extra artifact")
    roots, output, files = {}, {}, {}
    for module, info in sorted(reading.modules.items()):
        parts = module.split(".")
        if not all(re.fullmatch(r"[\w']+", part) for part in parts):
            raise ValueError(f"Unexpected module name {module}")
        ns = parts[0]
        if ns not in NAMESPACES or (ns == "docs" and module != "docs.milestones.LeanParity"):
            raise ValueError(f"Unclassified package {ns}")
        if ns not in roots:
            roots[ns] = chosen_library(libraries, ns)
        path = Path(*parts)
        source = sources[NAMESPACES[ns]] / path.with_suffix(".lean")
        artifact = roots[ns] / path.with_suffix(".olean")
        if reading.artifacts[module] != artifact or not artifact.is_file():
            raise ValueError(f"Wrong object for {module}")
        resolved = artifact.resolve(strict=True)
        if not any(resolved == base / path.with_suffix(".olean") for base in libraries):
            raise ValueError(f"Foreign artifact target for {module}")
        if not source.is_file() or not source.resolve().is_relative_to(sources[NAMESPACES[ns]]):
            raise ValueError(f"Wrong source for {module}")
        stat = resolved.stat()
        unique(files, (stat.st_dev, stat.st_ino), module)
        output[module] = dict(info, package=NAMESPACES[ns], source=sha(source), object=sha(artifact))
    return output


def read_environment(ctx, env):
    # Read the large stream incrementally. A timeout or a partial stream
    # cannot supply the required end record and a clean exit.
    with subprocess.Popen([ctx.prefix / "bin/lean", *FLAGS, PROBE], cwd=ROOT, env=env,
                          stdout=subprocess.PIPE, encoding="utf-8") as proc:
        limit = Timer(600, proc.kill)
        limit.start()
        try:
            result = observations(proc.stdout, ctx.sources["lean"] / "Lean", public_examples())
            if proc.wait(timeout=60) != 0:
                raise ValueError("Lean inventory failed")
            return result
        finally:
            limit.cancel()
            if proc.poll() is None:
                proc.kill()


def collect(ctx):
    with tempfile.TemporaryDirectory(prefix="parity-") as tmp:
        libraries = (Path(tmp), *ctx.libraries)
        env = dict(ctx.env, LEAN_PATH=os.pathsep.join(map(str, libraries)),
                   LATH_PARITY_INVENTORY="/dev/stdout")
        obj = Path(tmp) / EXAMPLE.with_suffix(".olean")
        obj.parent.mkdir(parents=True)
        query(ctx.prefix / "bin/lean", *FLAGS, "-o", obj, EXAMPLE, env=env)
        reading = read_environment(ctx, env)
        closure(reading.modules, imports())
        files = modules(reading, ctx.sources, libraries)
        return reading, files
