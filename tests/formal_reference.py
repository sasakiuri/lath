"""Isolated builds for the two public upstream reference qualifications."""

from contextlib import contextmanager
import gzip
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from tests.formal_audit import (check_build, check_comparator, printed_axioms,
                                read_records, reconcile)
from tools.formal_projects import (ANTHROPIC, AXIOMS, LEAN, MATHLIB, OPENAI,
                                   digest, environment, git, require)


ROOT = Path(__file__).resolve().parents[1]
INSPECT = ROOT / "backends/lean/formal/Inspect.lean"


def file_hash(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def name_array(names):
    """Avoid a deeply nested array term for multi-thousand-module drivers."""
    if len(names) <= 128:
        return "#[" + ", ".join("`" + n for n in names) + "]"
    require(all(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", n, re.ASCII) for n in names),
            "Unsupported module name in large inventory")
    return '(("' + " ".join(names) + '".splitOn " ").toArray.map String.toName)'


def inspect_source(project, challenge):
    if challenge:
        first = project.challenge
        modules = (first,)
        forbidden = [m for m in project.modules if m not in project.interfaces]
    else:
        first = project.solution
        modules = project.modules
        forbidden = (project.challenge,)
    return (f"import {first}\n" + INSPECT.read_text(encoding="utf-8")
            + "\nset_option maxHeartbeats 400000000 in\nrun_meta do\n"
            + f"  Lath.Reference.inspect {name_array(project.targets)} {name_array(modules)} "
            + f"{name_array(forbidden)} {str(challenge).lower()}\n")


@contextmanager
def workspace(files, packages):
    """Copy selected sources only, never the upstream build or project cache."""
    with tempfile.TemporaryDirectory(prefix="lath-fm-") as tmp:
        path = Path(tmp).resolve()
        for name, data in files.items():
            source = path / name
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(data)
        (path / ".lake").mkdir()
        (path / ".lake/packages").symlink_to(packages, target_is_directory=True)
        require(not (path / ".lake/build").exists(), "Stale project objects")
        yield path
        for name, data in files.items():
            require((path / name).read_bytes() == data, f"Changed during build {name}")


def fresh_sources(path, packages, expected):
    """Verify every input and the isolated package link before the first build."""
    link = path / ".lake/packages"
    require(link.is_symlink() and link.resolve(strict=True) == packages, "Foreign package path")
    folders = {path / ".lake"}
    for name in expected:
        folders.update(path / p for p in Path(name).parents)
    seen = {}
    for item in path.rglob("*"):
        if item == link:
            continue
        name = item.relative_to(path).as_posix()
        require(not item.is_symlink(), f"Linked project input {name}")
        require(item.suffix not in (".olean", ".ilean") and name != ".lake/build",
                f"Stale object or build directory {name}")
        if item.is_dir():
            require(item in folders, f"Unexpected directory {name}")
            continue
        require(name in expected and item.is_file() and item.stat().st_nlink == 1,
                f"Unexpected project input {name}")
        seen[name] = file_hash(item)
        require(seen[name] == expected[name], f"Changed project input {name}")
    require(seen == expected, "Missing project input")
    return seen


def objects(path, modules):
    folder = path / ".lake/build/lib/lean"
    result = {}
    for file in folder.rglob("*.olean"):
        key = ".".join(file.relative_to(folder).with_suffix("").parts)
        require(file.resolve() == file and key not in result, f"Shadow object {key}")
        result[key] = file_hash(file)
    require(result.keys() == set(modules), "Unexpected project object inventory")
    return result


def command(path, env, argv, log, output=None, *, timeout=3600):
    print("  " + " ".join(argv), flush=True)
    process = subprocess.run(argv, cwd=path, env=env, timeout=timeout, stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = process.stdout.decode()
    if process.returncode:
        raise RuntimeError(f"{argv!r} exited {process.returncode}\n{text[-4000:]}")
    clean = text.replace(str(path), "<build>")
    if output:
        (output / f"{len(log):02d}.txt").write_text(clean, encoding="utf-8")
    log.append({"argv": argv, "exit": process.returncode, "logSHA256": digest(clean.encode())})
    return text


def inspect(project, path, env, log, challenge, output):
    name = "LathChallenge" if challenge else "LathAudit"
    source = path / (name + ".lean")
    source.write_text(inspect_source(project, challenge), encoding="utf-8")
    raw = source.with_suffix(".jsonl")
    require(not raw.exists(), f"Stale {name}")
    command(path, env, ["lake", "env", "lean", source.name], log, output)
    with raw.open(encoding="utf-8") as rows:
        parsed = read_records(rows)
    if output:
        with raw.open("rb") as inputs, gzip.open(output / (raw.name + ".gz"), "xb") as dest:
            dest.writelines(inputs)
    log[-1].update(sourceSHA256=file_hash(source), recordsSHA256=file_hash(raw))
    return parsed


def compare(project, path, env, output):
    log = []

    def run(args):
        return command(path, env, args, log, output)

    built = check_build(project, run(project.build))
    artifacts = objects(path, project.import_roots)
    script = "scripts/PrintAxioms.lean"
    if not (path / script).is_file():
        script = "PrintAxioms.lean"
        (path / script).write_text(
            f"import {project.solution}\n" + "".join(
                f"#print axioms {name}\n" for name in project.targets), encoding="utf-8")
    printed = printed_axioms(project, run(["lake", "env", "lean", script]))
    log[-1]["sourceSHA256"] = file_hash(path / script)
    original = inspect(project, path, env, log, False, output)
    expected = inspect(project, path, env, log, True, output)
    audit = reconcile(project, original, expected, printed)
    for target in audit["targets"]:
        print(" ", target["name"], target["solution"]["core"],
              target["transitive"], "declarations", target["axioms"], flush=True)
    text = run(["lake", "env", "comparator", project.config])
    comparator = check_comparator(project, text)
    require(artifacts == objects(path, project.import_roots), "Changed Comparator inputs")
    for verdict in comparator["verdicts"]:
        print(" ", verdict)
    return dict(commands=log, built=built, objects=artifacts, comparator=comparator, audit=audit)


def output_directory(task):
    directory = os.environ.get("LATH_FORMAL_RESULTS")
    if directory:
        path = Path(directory).resolve(strict=True) / task
        path.mkdir()  # Never overwrite a previous run.
        return path
    return None


def publish(report, output):
    data = (json.dumps(report, sort_keys=True, ensure_ascii=False, indent=2) + "\n").encode()
    if output:
        with (output / "report.json").open("xb") as stream:
            stream.write(data)
    else:
        print(data.decode())
    print("  report SHA256", digest(data), flush=True)


class Reference(unittest.TestCase):
    project = None

    @classmethod
    def setUpClass(cls):
        if not os.environ.get("LATH_FORMAL_MATH_ROOT"):
            raise ValueError("Provision LATH_FORMAL_MATH_ROOT as described in docs/formal-builds.md")
        cls.root = Path(os.environ["LATH_FORMAL_MATH_ROOT"]).resolve(strict=True)
        cls.files = cls.project.inputs(cls.root)
        cls.env = environment(cls.root, cls.project)

    def test_foreign_lock(self):
        project = self.project
        other = OPENAI if project == ANTHROPIC else ANTHROPIC
        # Both projects pin the same Mathlib. The surrounding locks still differ.
        with self.assertRaisesRegex(ValueError, "Foreign lock"):
            project.validate({**self.files, "lake-manifest.json": b"{}"})
        self.assertNotEqual(project.manifest, other.manifest)
        manifest = json.loads(self.files["lake-manifest.json"])
        manifest["packages"] = [p for p in manifest["packages"] if p["name"] == "mathlib"]
        with self.assertRaisesRegex(ValueError, "Foreign lock"):
            project.validate({**self.files, "lake-manifest.json": json.dumps(manifest).encode()})

    def test_missing_target_or_changed_settings(self):
        config = self.project.config
        for field, value, error in (
            ("theorem_names", list(self.project.targets[:-1]), "Changed theorem inventory"),
            ("enable_nanoda", not self.project.nanoda, "Changed comparison settings"),
            ("permitted_axioms", [*AXIOMS, "sorryAx"], "Changed comparison settings"),
        ):
            spec = json.loads(self.files[config])
            spec[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                self.project.validate({**self.files, config: json.dumps(spec).encode()})

    def test_reference(self):
        project = self.project
        output = output_directory(project.task)
        packages, pins = project.packages(self.root, self.files, self.env)
        with workspace(self.files, packages) as path:
            result = compare(project, path, self.env, output)
        self.assertEqual(project.inputs(self.root), self.files)
        self.assertEqual(project.packages(self.root, self.files, self.env), (packages, pins))
        self.assertEqual(self.env, environment(self.root, project))
        result.update(
            version=1, task=project.task, project=project.checkout, upstream=project.revision,
            lath=git(ROOT, "rev-parse", "HEAD").decode().strip(), lean=LEAN, mathlib=MATHLIB,
            tools=project.tools, packages=pins, allowedAxioms=AXIOMS, lock=project.manifest,
            inputs={name: digest(data) for name, data in self.files.items()},
        )
        publish(result, output)
