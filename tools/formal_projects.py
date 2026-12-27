"""Reviewed source and environment boundaries for the public FM projects.

No provisioning, project discovery or command interpretation. Only the two
committed upstream trees, their selected files and their provisioned package
directories enter the build. A run has its own project and output directory.
"""

from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TOOLS = {
    "comparator": "d03acab154d269c06e60e4de7e4cc85deebff94b",
    "lean4export": "076e8e57707e813375e8f9da8bf989799ace9680",
    "landrun": "811cfff51ceaf3d9843708aa6d22e9b84ccac8b4",
    "nanoda": "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929",
}
AXIOMS = ("propext", "Quot.sound", "Classical.choice")


def digest(data):
    return sha256(data).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def run(argv, cwd, env, *, timeout=180, output=None):
    process = subprocess.run(argv, cwd=cwd, env=env, timeout=timeout, stdin=subprocess.DEVNULL,
                             stdout=output or subprocess.PIPE, stderr=subprocess.PIPE)
    if process.returncode:
        detail = (process.stderr + (process.stdout or b""))[-4000:].decode(errors="replace")
        raise RuntimeError(f"{argv!r} exited {process.returncode}\n{detail}")
    return process.stdout or b""


def git(cwd, *args, env=None):
    return run(["git", "--no-replace-objects", "-c", "core.fsmonitor=false", *args],
               cwd, env if env is not None else os.environ)


def module_file(module):
    return module.replace(".", "/") + ".lean"


def blobs(repo, revision, directory, names):
    """Compare each selected path to one full Git blob in a single process."""
    require(names and len(set(names)) == len(names)
            and all(n and not any(c in n for c in "\n\r\0")
                    and not Path(n).is_absolute() and ".." not in Path(n).parts for n in names),
            "Invalid upstream file inventory")
    queries = "".join(f"{revision}:{directory}/{n}\n" for n in names).encode()
    result = subprocess.run(
        ["git", "--no-replace-objects", "-c", "core.fsmonitor=false", "cat-file", "--batch"],
        cwd=repo, env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="file"),
        capture_output=True, input=queries, timeout=180, check=True,
    )
    stream = BytesIO(result.stdout)
    for name in names:
        header = stream.readline().split()
        require(len(header) == 3 and header[1] == b"blob" and header[2].isdigit(),
                f"Expected an upstream blob for {name}")
        size = int(header[2])
        data = stream.read(size)
        require(len(data) == size and stream.read(1) == b"\n", f"Truncated Git object {name}")
        yield name, data
    require(not stream.read(1), "Unexpected upstream object")


def parsed_headers(root, upstream, files, env):
    """Use the pinned parser on the reviewed source bytes, without importing modules."""
    parser = Path(__file__).resolve().parents[1] / "backends/lean/formal/Imports.lean"
    names = [module_file(m) for m in upstream.import_roots]
    path = root / upstream.checkout / upstream.directory
    require(all((path / n).read_bytes() == files[n] for n in names), "Changed upstream module")
    result = {}
    # Bound the argument list even for several thousand long module names.
    for start in range(0, len(names), 400):
        group = names[start:start + 400]
        rows = run(["lean", "--run", str(parser), *group], path, env).decode().splitlines()
        for expected, line in zip(group, rows, strict=True):
            name, imports = json.loads(line)
            require(name == expected and isinstance(imports, list)
                    and all(isinstance(i, str) and i for i in imports), "Invalid import header")
            result[name[:-5].replace("/", ".")] = imports
    require(len(result) == len(names), "Duplicate import header")
    return result


@dataclass(frozen=True)
class Toolchain:
    version: str
    lean: str
    mathlib: str
    directory: str
    tools: tuple[tuple[str, str], ...]
    landrun_wrapper: tuple[str, str] | None = None


LEAN_4341 = Toolchain("4.34.1", LEAN, MATHLIB, "tools34", tuple(TOOLS.items()))


@dataclass(frozen=True)
class Project:
    task: str
    checkout: str
    revision: str
    directory: str
    manifest: str
    config: str
    config_hash: str
    solution: str
    challenge: str
    targets: tuple[str, ...]
    library: tuple[str, ...]
    extras: tuple[str, ...]
    nanoda: bool
    interfaces: tuple[str, ...] = ()
    toolchain: Toolchain = LEAN_4341
    library_root: str | None = None
    default_build: bool = False

    @property
    def tools(self):
        return {k: v for k, v in self.toolchain.tools if k != "nanoda" or self.nanoda}

    @property
    def modules(self):
        return self.library + self.interfaces + (() if self.solution in self.library else (self.solution,))

    @property
    def import_roots(self):
        return self.modules + (self.challenge,)

    @property
    def build(self):
        if self.default_build:
            return ["lake", "build"]
        return ["lake", "build", self.solution, self.challenge]

    def inputs(self, root):
        """Read bytes from the exact Git objects, and require matching files on disk."""
        repo = root / self.checkout
        require(git(repo, "rev-parse", "HEAD").decode().strip() == self.revision, "Foreign revision")
        project = repo / self.directory
        names = ["lean-toolchain", "lake-manifest.json", self.config, *self.extras,
                 *(module_file(m) for m in self.import_roots)]
        folder = self.library_root or Path(module_file(self.library[0])).parent
        actual = {p.relative_to(project).as_posix() for p in (project / folder).rglob("*.lean")}
        require(actual == set(map(module_file, self.library)), "Missing or additional library module")
        if self.checkout == "openai":
            patches = git(project, "ls-tree", "-r", "--name-only", self.revision, "--", "patches/")
            names.extend(patches.decode().splitlines())
        files = {}
        for name, data in blobs(repo, self.revision, self.directory, names):
            path = project / name
            require(path.resolve() == path and path.is_file(), f"Missing source {name}")
            require(data == path.read_bytes(), f"Uncommitted upstream source {name}")
            files[name] = data
        self.validate(files)
        return files

    def validate(self, files):
        manifest = files["lake-manifest.json"]
        require(digest(manifest) == self.manifest, "Foreign lock")
        packages = json.loads(manifest)["packages"]
        require([p["rev"] for p in packages if p["name"] == "mathlib"] == [self.toolchain.mathlib],
                "Unexpected Mathlib revision")
        pin = f"leanprover/lean4:v{self.toolchain.version}\n".encode()
        require(files["lean-toolchain"] == pin, "Foreign Lean pin")
        config = files[self.config]
        spec = json.loads(config)
        require(spec["theorem_names"] == list(self.targets), "Changed theorem inventory")
        require(spec == dict(challenge_module=self.challenge, solution_module=self.solution,
                             theorem_names=list(self.targets), definition_names=[],
                             permitted_axioms=list(AXIOMS), enable_nanoda=self.nanoda)
                and digest(config) == self.config_hash, "Changed comparison settings")
        if self.checkout == "openai":
            entry = (f"    - comparator_config: {self.config}\n"
                     f"      declaration: {self.targets[-1]}\n"
                     f"      file: {module_file(self.solution)}\n")
            catalogue = files["formalization.yaml"].decode()
            require(catalogue.count(entry) == 1 and catalogue.count(self.config) == 1,
                    "Catalogue mismatch")

    def packages(self, root, files, env):
        directory = root / self.checkout / self.directory / ".lake/packages"
        require(directory.resolve() == directory and directory.is_dir(), "Missing private package root")
        entries = json.loads(files["lake-manifest.json"])["packages"]
        pins = {}
        for entry in entries:
            name = entry["name"].strip("«»")
            require(re.fullmatch(r"[A-Za-z0-9_-]+", name) and name not in pins
                    and entry["type"] == "git", "Unexpected dependency")
            package = directory / name
            require(not package.is_symlink() and (package / ".git").is_dir(),
                    f"Missing pinned package {name}")
            head = git(package, "rev-parse", "HEAD", env=env).decode().strip()
            require(head == entry["rev"], f"Changed dependency revision {name}")
            patch = f"patches/{name}-lean4341.patch"
            check_tree(package, head, files.get(patch), env)
            reject_shadows(package, self.import_roots)
            pins[name] = head
        applied = {f"patches/{name}-lean4341.patch" for name in pins}
        require(all(k in applied for k in files if k.endswith(".patch")), "Unused dependency patch")
        return directory, pins


def reject_shadows(package, modules):
    """External package search paths may not supply a project module."""
    for module in modules:
        base = module.replace(".", "/")
        for root in (package, package / ".lake/build/lib/lean"):
            for ext in (".lean", ".olean"):
                path = root / (base + ext)
                require(not path.exists() and not path.is_symlink(), f"Shadow module {module}")


def check_tree(path, rev, patch, env):
    """Compare the whole package with HEAD plus its one reviewed compatibility patch.

    Building a temporary index catches unrelated edits even if a reverse
    patch check would succeed. Leave the provisioned Git index untouched.
    """
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        shadow = dict(env, GIT_INDEX_FILE=str(tmp / "index"),
                      GIT_OBJECT_DIRECTORY=str(tmp / "objects"),
                      GIT_ALTERNATE_OBJECT_DIRECTORIES=str(path / ".git/objects"))
        (tmp / "objects").mkdir()
        git(path, "read-tree", rev, env=shadow)
        if patch is not None:
            delta = tmp / "compatibility.patch"
            delta.write_bytes(patch)
            git(path, "apply", "--cached", str(delta), env=shadow)
        changes = git(path, "diff", "--no-ext-diff", "--no-textconv", "--name-only", env=shadow)
        extras = git(path, "ls-files", "--others", "--exclude-standard", env=shadow)
        require(not changes and not extras, f"Unexpected dependency edits {path.name}")


OPENAI = Project(
    "OA02", "openai", "25d68c071b4859f800ddbe07a3d51f37830104d2", "lean",
    "b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168",
    "ComparatorChallenges/DaugavetModuli.json",
    "351b9e76846a012f194810e1d39366e5a6d5156496dc83a76a429c5890269bff",
    "OAI.Analysis.Daugavet.Main", "ComparatorChallenges.DaugavetModuli",
    ("OAI.ExactModuli.exact_main", "OAI.ExactModuli.kadets_werner_existence",
     "OAI.ExactModuli.exact_example"),
    tuple("OAI.Analysis.Daugavet." + m for m in """
        Model Clipping LowerBounds Slices Diameter UpperBounds EquivalentNorm ExactModuli
        SliceCharacterization Multipliers TailEstimates SignAverages HeavyTails ProductModels
        WholeBallCoefficients ProductSeparation WholeBallConcentration Recovery FiniteCoordinates
        ProductOperators ProductApproximation Joining Enlargement MeasureDistance Stages ClosedUnion
        LimitingSlices Main
    """.split()),
    ("lakefile.lean", "formalization.yaml", "LICENSE"), False,
)
ANTHROPIC = Project(
    "RP02", "anthropic", "6bb031d7ecd6f25331359cd20e5d4333f389da9b", "isp-hilbert-spaces",
    "9cffea8c003e66317e360bd26f2ed0dda226720079bac20469fb4be3255031aa",
    "comparator.json", "369d377bfb592c68c87fdddfa9c09d0da902618c3b048446528774f578ced62b",
    "Solution", "Challenge", ("Solution.onL2", "Solution.not_ISP", "Solution.hilbert_space_form"),
    tuple("Minimal." + m for m in """
        Blocks Slots Lemma1 Lemma2Setup Lemma2Reach Lemma2Split Lemma2 Tower Construction Limit Main
    """.split()),
    ("lakefile.toml", "scripts/PrintAxioms.lean", "LICENSE", "NOTICE"), True, ("Statement",),
    default_build=True,
)


def environment(root, project):
    """Use the project’s provisioned Lean and fixed comparison tools."""
    compiler = project.toolchain
    directory = root / compiler.directory
    env = {k: v for k, v in os.environ.items()
           if k in {"HOME", "PATH", "LANG", "LC_ALL", "LAKE_HOME", "TMPDIR"}}
    env.update(GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0",
               MATHLIB_NO_CACHE_ON_UPDATE="1", LEAN_NUM_THREADS="3", LEAN_ABORT_ON_PANIC="1")
    require(run(["lean", "--githash"], root, env).decode().strip() == compiler.lean,
            "Wrong Lean compiler")
    lake = run(["lake", "--version"], root, env).decode().strip()
    require(lake.endswith(f"(Lean version {compiler.version})"), "Wrong Lake")
    for tool, pin in project.tools.items():
        repo = directory / tool
        require(git(repo, "rev-parse", "HEAD", env=env).decode().strip() == pin
                and not git(repo, "status", "--porcelain", env=env), f"Unpinned {tool}")
        name = "nanoda_bin" if tool == "nanoda" else tool
        path = shutil.which(name, path=env["PATH"])
        expected = {"landrun": directory / "bin/landrun",
                    "nanoda": repo / "target/release/nanoda_bin"}.get(tool, repo / ".lake/build/bin" / name)
        require(path and Path(path).resolve() == expected, f"Wrong {tool} path")
        if tool != "comparator":
            env["COMPARATOR_" + tool.upper()] = str(Path(path).resolve())
    if compiler.landrun_wrapper:
        script, expected_hash = compiler.landrun_wrapper
        wrapper = root / project.checkout / project.directory / script
        require(script in project.extras and wrapper.resolve() == wrapper
                and wrapper.is_file() and os.access(wrapper, os.X_OK)
                and digest(wrapper.read_bytes()) == expected_hash, "Foreign Landrun wrapper")
        env["PALOMAR_LANDRUN_BIN"] = env["COMPARATOR_LANDRUN"]
        env["COMPARATOR_LANDRUN"] = str(wrapper)
    return env
