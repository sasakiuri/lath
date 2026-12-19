"""A05. Exercise a relocated installation with no checkout or tools on PATH."""

from contextlib import ExitStack
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tomllib
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import syntax
from tests import qualification_ci as ci, qualification_editor as editor
from tests import qualification_modules as modules, qualification_repairs as repairs
from tests import qualification_service as service, qualification_toolchain as commands
from tools import install
from tools.qualify import SUITES, execute, file_hash


ROOT = install.ROOT
ORACLE = "979aec4e7e348fee3384ca8a806e9cb33f372608"
ARCHIVE = ROOT / "docs/baseline/python-oracle-979aec4.tar.gz"
BACKEND = Path("lib/lath")


def inventory(prefix):
    files = {}
    for path in sorted(prefix.rglob("*")):
        if path.is_symlink():
            raise AssertionError(f"Unexpected link: {path}")
        if path.is_file() and path != prefix / "SHA256SUMS":
            files[path.relative_to(prefix).as_posix()] = file_hash(path)
    return files


def launched(trace):
    """Keep every traced call. The supervisor kills its worker group at shutdown."""
    paths = []
    for line in trace.splitlines():
        if re.fullmatch(r'\d+\s+\+\+\+ killed by SIGKILL \+\+\+', line):
            continue
        if re.fullmatch(r'\d+\s+--- SIGCHLD \{.*\} ---', line):
            continue
        match = re.fullmatch(r'\d+\s+execve\("([^"]+)", .*\)\s+= 0', line)
        if match is None:
            raise AssertionError("Unexpected system call or trace record: " + line[:256])
        paths.append(Path(match[1]))
    return paths


class ArchiveTests(unittest.TestCase):
    def test_oracle(self):
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=ROOT)

        paths = git("ls-tree", "-r", "--name-only", ORACLE, "LICENSE", "lath").decode().splitlines()
        self.assertEqual(len(paths), 19)
        with tarfile.open(ARCHIVE, "r:gz") as archive:
            self.assertEqual([m.name for m in archive if m.isfile()], paths)
            self.assertTrue(all(m.isfile() or m.isdir() and m.name == "lath" for m in archive))
            for name in paths:
                original = git("cat-file", "blob", ORACLE + ":" + name)
                self.assertEqual(archive.extractfile(name).read(), original)
                self.assertEqual((ROOT / name).read_bytes(), original)
        print("A05 oracle", ORACLE, file_hash(ARCHIVE), len(paths))

    def test_trace(self):
        startup = '11 execve("/test/bin/lath", ["lath"], 0x1) = 0\n'
        shutdown = '14 +++ killed by SIGKILL +++\n'
        self.assertEqual(launched(startup + shutdown), [Path("/test/bin/lath")])
        for call in ('socket(AF_INET, SOCK_STREAM, 0) = 3', 'connect(3, ...) = -1',
                     'execve("/bin/python", [], 0) = -1 ENOENT', 'unexpected'):
            with self.assertRaises(AssertionError):
                launched(startup + "12 " + call + "\n" + shutdown)

    def test_collision(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            source, target = root / "staged", root / "destination"
            source.mkdir()
            (source / "sentinel").write_text("original")
            target.mkdir()
            for link in (False, True):
                if link:
                    target.rmdir()
                    target.symlink_to(source)
                before = modules.snapshot(root)
                with self.assertRaises(FileExistsError):
                    install.publish(source, target)
                with self.assertRaises(FileExistsError):
                    install.install(target)
                self.assertEqual(modules.snapshot(root), before)


class DistributionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(cls.enterClassContext(TemporaryDirectory()))
        original = cls.root / "initial"
        cls.prefix = cls.root / "moved installation"
        cls.work = cls.root / "manuscripts"
        cls.work.mkdir()
        cls.home = cls.root / "empty"
        cls.home.mkdir()
        cls.host = cls.prefix / "bin/lath"
        cls.env = {"HOME": str(cls.home), "PATH": str(cls.prefix / "bin")}
        pin = file_hash(install.HOST)
        subprocess.run([sys.executable, ROOT / "tools/install.py", "--prefix", original],
                       check=True, cwd=cls.work, timeout=900, stdout=sys.stderr)
        original.rename(cls.prefix)
        if pin != file_hash(cls.host) or pin != file_hash(install.HOST):
            raise AssertionError("Distribution changed during installation")
        print("A05 relocated", pin, file_hash(cls.prefix / "SHA256SUMS"), flush=True)

    def command(self, *args, status=0, extra=None, trace=None):
        argv = ["lath", *args, "--json"]
        if trace:
            argv = [shutil.which("strace"), "--seccomp-bpf", "-qq", "-f", "-s", "4096", "-o", trace, "-e",
                    "trace=%network,execve,execveat", *argv]
        p = subprocess.run(argv, env=self.env | (extra or {}), cwd=self.work,
                           capture_output=True, timeout=600)
        self.assertEqual((p.returncode, p.stderr), (status, b""), (args, p.stdout[:400]))
        response = json.loads(p.stdout, object_pairs_hook=modules.unique)
        self.assertEqual((response["command"], response["exitCode"]), (args[0], status))
        return response

    def test_tree(self):
        self.assertEqual([x.name for x in self.host.parent.iterdir()], ["lath"])
        version = tomllib.loads((ROOT / "crates/lath/Cargo.toml").read_text())["package"]["version"]
        self.assertEqual(subprocess.check_output([self.host, "--version"], env=self.env, text=True),
                         f"lath {version}\n")
        help_text = subprocess.check_output([self.host, "--help"], env=self.env, text=True)
        sections = help_text.split("\n\n")[1].splitlines()
        groups = [re.split(r" {2,}", row, maxsplit=1) for row in sections]
        self.assertEqual([title for title, _ in groups],
                         ["Project", "Manuscript", "Proof step", "Exchange", "Services"])
        self.assertCountEqual([name for _, names in groups for name in names.split()],
                              [name for group in commands.COMMANDS.values() for name in group])
        self.assertFalse(any(self.prefix.rglob("*.py*")))
        self.assertNotIn(os.fsencode(ROOT), self.host.read_bytes())
        self.assertNotIn(os.fsencode(Path.home()), self.host.read_bytes())
        files = inventory(self.prefix)
        lines = (self.prefix / "SHA256SUMS").read_text().splitlines()
        self.assertEqual(lines, [f"{digest}  {name}" for name, digest in files.items()])
        expected = dict()
        for line in (ROOT / install.PINS).read_text().splitlines():
            digest, name = line.split("  ", 1)
            self.assertNotIn(name, expected)
            expected[name] = digest
        self.assertEqual(len(expected), 1949)
        expected.update({name: file_hash(ROOT / name) for name in install.INPUTS})
        self.assertEqual({name.removeprefix("lib/lath/"): sha for name, sha in files.items()
                          if name.startswith("lib/lath/")}, expected)
        for name in ("Lath/LICENSE", "Lean/LICENSE", "Lean/LICENSES", "mathlib/LICENSE",
                     "Rust/COPYRIGHT-library.html"):
            self.assertIn("share/licenses/" + name, files)
        for name, pin in install.RUNTIME_NOTICES.items():
            self.assertEqual(files["share/licenses/" + name], pin)
        print("A05 inventory", len(files), "files, 1949 pinned backend inputs")

    def test_offline(self):
        target = self.work / "Main.lath"
        guide = (ROOT / "docs/installation.md").read_text()
        example = guide.split("```text\n", 1)[1].split("```", 1)[0]
        self.assertEqual(example, commands.CLEAN)
        target.write_text(example)
        self.addCleanup(target.unlink)
        before = modules.snapshot(self.work)
        snapshots = set()
        for name in ("doctor", "check", "lint", "test", "audit", "verify", "ci"):
            trace = self.root / (name + ".trace")
            result = self.command(name, *([] if name == "doctor" else [target]), trace=trace)
            if name == "doctor":
                self.assertEqual(result["result"]["backend"]["trustLevel"], 0)
                self.assertEqual(result["result"]["environment"]["compiler"]["sha256"], file_hash(self.host))
            else:
                self.assertEqual(result["revisions"], {"Main.lath": service.digest(commands.CLEAN)})
                snapshots.add(result["snapshot"])
            self.assertIs(result["result"]["verified"], name == "verify")
            if name == "ci":
                ci.CiTests().report(result, 0)
            # Trace the entire process tree, including failed execution attempts.
            # Permit only the host and its private Lean. Reject all socket calls.
            paths = launched(trace.read_text())
            self.assertEqual(paths, [self.host, self.prefix / BACKEND / "bin/lean"])
            self.assertEqual(modules.snapshot(self.work), before)
            self.assertEqual(list(self.home.iterdir()), [])
            print("A05 offline", name, "host and private Lean only", result["snapshot"], flush=True)
        self.assertEqual(len(snapshots), 1)

    def test_project(self):
        self.work = Path(self.enterContext(TemporaryDirectory(dir=self.root)))
        target = self.work / "Main.lath"
        target.write_text(commands.CLEAN)
        before = modules.snapshot(self.work)
        refused = self.command("init", ".", "--name", "Study", status=2)
        self.assertEqual(refused["error"]["code"], "package.unsafe_path")
        self.assertEqual(modules.snapshot(self.work), before)
        self.command("init", self.work, "--name", "Study")
        before = modules.snapshot(self.work)
        build = self.command("build", self.work)
        self.assertEqual(build["result"]["order"], ["Study.Main"])
        passed = self.command("ci", self.work)
        ci.CiTests().report(passed, 0)
        self.assertEqual(modules.snapshot(self.work), before)
        target.write_text(commands.OPEN)
        before = modules.snapshot(self.work)
        for name in ("verify", "ci"):
            failed = self.command(name, "Main.lath", status=1)
            self.assertIs(failed["result"]["verified"], False)
            self.assertIn("proof.hole", [d["code"] for d in failed["diagnostics"]])
            self.assertNotEqual(failed["snapshot"], passed["snapshot"])
            self.assertEqual(modules.snapshot(self.work), before)
        print("A05 project", passed["snapshot"], "open obligation refused")

    def test_substitution(self):
        def refused(extra=None):
            report = self.command("doctor", status=3, extra=extra)
            self.assertIsNone(report["result"])
            self.assertEqual(report["error"]["code"], "package.environment")

        resource = self.prefix / BACKEND
        for key in ("LEAN_SYSROOT", "LEAN_PATH"):
            refused({key: str(self.work)})
        for rel in ("bin/lean", "lib/lean/Init.olean", "backends/lean/Main.lean",
                    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean"):
            path = resource / rel
            saved = self.root / "saved"
            path.rename(saved)
            try:
                refused()
                path.symlink_to(saved)
                refused()
                path.unlink()
                path.write_bytes(b"changed")
                path.chmod(0o755)
                refused()
            finally:
                saved.replace(path)
        fake = self.work / "lean"
        fake.write_text('#!/bin/sh\nexit 17\n')
        fake.chmod(0o755)
        self.addCleanup(fake.unlink)
        result = self.command("doctor", extra={"PATH": str(self.work) + ":" + self.env["PATH"]})
        self.assertEqual(result["result"]["state"], "ready")
        print("A05 rejected missing, linked and substituted backend files and ambient overrides")

    def test_shared(self):
        # Reuse the exact registered cases, transcripts and assertions. Change
        # only the selected executable. Cargo's internal mutation control and
        # the independent Python oracle remain development-only checks.
        suite = SUITES["U04"]
        self.assertEqual(len(suite.cases), 15)
        self.assertEqual(suite.module, ci.__name__)
        with ExitStack() as stack:
            for module in (syntax, ci, commands, editor, modules, repairs, service):
                stack.enter_context(patch.object(module, "BINARY", self.host))
            names = [suite.module + "." + case for case in suite.cases]
            tests = unittest.defaultTestLoader.loadTestsFromNames(names)
            execute(tests, names)
        self.assertEqual(file_hash(self.host), file_hash(install.HOST))
        print("A05 installed U04 cases", *names)
