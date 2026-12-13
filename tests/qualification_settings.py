"""U01. Probe the release-mode Rust resolver on isolated public project trees."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "target/release/lath-preview"
MINIMAL = 'schema = 1\n[package]\nname = "Bounds"\nversion = "1.0.0"\n'
ADVISORIES = (
    "lint.shorthand", "lint.notation", "lint.mixed_notation", "lint.unused_variable",
    "lint.unused_assumption", "lint.duplicate_assumption", "lint.redundant_step",
    "lint.automation", "lint.vacuity", "lint.procedural", "lint.library_names",
)


def snapshot(root):
    result = {}
    for path in [root, *root.rglob("*")]:
        info = path.lstat()
        data = None
        if stat.S_ISREG(info.st_mode) and info.st_mode & 0o444:
            data = path.read_bytes()
        elif stat.S_ISLNK(info.st_mode):
            data = path.readlink()
        result[path] = (info.st_ino, info.st_mode, info.st_mtime_ns, info.st_ctime_ns, data)
    return result


class SettingsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.root = self.base / "study"
        self.file = self.root / "src/sub/π.lath"
        self.file.parent.mkdir(parents=True)
        self.file.write_bytes("theorem larger\r\n  show ∃ n : ℕ, 0 < n\r\n".encode())
        self.manifest = self.root / "lath.toml"
        self.lock = self.root / "lath.lock"

    def probe(self, target=None, *, reject=None, **options):
        request = {"target": str(target or self.file), **options}
        before = snapshot(self.base)
        proc = subprocess.run(
            [BINARY, "settings"], input=json.dumps(request), text=True,
            cwd=self.base, capture_output=True, timeout=5,
        )
        self.assertEqual(before, snapshot(self.base), "discovery modified the project")
        self.assertEqual(proc.returncode, 0 if reject is None else 2, proc.stderr + proc.stdout)
        reply = json.loads(proc.stdout)
        if reject is not None:
            self.assertEqual(set(reply), {"error"})
            self.assertTrue(reply["error"]["message"])
            self.assertIn(reject, reply["error"]["message"])
            return
        canonical = json.dumps(
            reply["settings"], sort_keys=True, separators=(",", ":"), ensure_ascii=False,
        ).encode()
        self.assertEqual(reply["settingsSha256"], hashlib.sha256(canonical).hexdigest())
        self.assertNotIn(str(self.base).encode(), canonical)
        return reply

    def test_defaults(self):
        reply = self.probe()
        self.assertEqual(reply["root"], str(self.file.parent))
        self.assertEqual(reply["origin"], "standalone")
        self.assertIsNone(reply["manifestSha256"])
        settings = {
            "package": None, "dependencies": {}, "schema": 1, "environment": "pinned",
            "encoding": "UTF-8", "formatter": "canonical", "budget": 512,
            "budgetOverride": None, "depth": 8,
            "foundation": ["Classical.choice", "Quot.sound", "propext"],
            "advisories": dict.fromkeys(ADVISORIES, "warning"),
            "testCases": None, "bibliography": None,
        }
        self.assertEqual(reply["settings"], settings)
        self.probe(root=str(self.root), reject="missing")
        self.probe(self.root, reject="manifest")
        for name in ("LATH.LOCK", "LaTh.lOCk", "Lath.toml", "lAtH.TOML"):
            with self.subTest(orphan=name):
                alias = self.file.parent / name
                alias.write_bytes(b"orphan")
                self.probe(reject="noncanonical metadata name")
                alias.unlink()
        self.lock.write_bytes(b"orphan")
        self.probe(reject="missing")
        self.manifest.write_text(MINIMAL)
        settings["package"] = {"name": "Bounds", "version": "1.0.0"}
        self.assertEqual(self.probe()["settings"], settings)
        # Discovery also works above the bounded directory scan threshold.
        large = self.root / "many"
        large.mkdir()
        for index in range(256):
            (large / f"Lath.toml.{index}").touch()
        self.assertEqual(self.probe(large)["settings"], settings)
        (large / "LATH.TOML").symlink_to("absent")
        self.probe(large, reject="noncanonical metadata name")

    def test_discovery(self):
        manifest = (ROOT / "docs/specification/project.md").read_text().split("```toml\n")[1].split("```")[0]
        self.manifest.write_text(manifest)
        self.lock.write_bytes(b"lock bytes are outside configuration discovery\n")
        (self.root / "vendor/Order").mkdir(parents=True)
        expected = self.probe()
        self.assertEqual(expected["root"], str(self.root))
        self.assertEqual(expected["origin"], "lath.toml")
        self.assertEqual(expected["settings"]["dependencies"],
                         {"Order": {"path": "vendor/Order", "version": "1.2.0"}})
        self.assertEqual(expected["settings"]["advisories"]["lint.notation"], "error")
        self.assertEqual(expected["settings"]["testCases"], ["tests/inclusion.json"])
        self.assertEqual(expected["settings"]["bibliography"], "references.bib")
        for target in [self.file, self.file.parent, self.root, self.file.relative_to(self.base)]:
            self.assertEqual(self.probe(target), expected)
            self.assertEqual(self.probe(target, root="study"), expected)
        # A nearer malformed boundary must never be skipped. A marker
        # above the selected manifest must never affect discovery.
        (self.base / "LATH.LOCK").touch()
        self.assertEqual(self.probe(), expected)
        for directory in (self.root, self.root / "src"):
            for name in ("LaTH.ToMl", "LATH.LOCK"):
                with self.subTest(directory=directory, name=name):
                    alias = directory / name
                    alias.touch()
                    self.probe(reject="noncanonical metadata name")
                    self.probe(root="study", reject="noncanonical metadata name")
                    alias.unlink()
        if os.geteuid() != 0:
            # Search permission suffices. Do not require a directory listing.
            ancestor = self.root / "src"
            mode = stat.S_IMODE(ancestor.stat().st_mode)
            for mixed in (False, True):
                alias = ancestor / "lath.locK"
                if mixed:
                    alias.touch()
                try:
                    ancestor.chmod(0o111)
                    if mixed:
                        self.probe(reject="noncanonical metadata name")
                    else:
                        self.assertEqual(self.probe(), expected)
                finally:
                    ancestor.chmod(mode)
                    alias.unlink(missing_ok=True)
        self.probe(root=str(self.file.parent), reject="missing")
        outside = self.base / "other.lath"
        outside.touch()
        self.probe(outside, root="study", reject="outside")
        nested = self.root / "src/lath.toml"
        nested.write_text(MINIMAL)
        self.assertEqual(self.probe()["root"], str(nested.parent))
        self.probe(root="study", reject="boundary")
        nested.write_text("schema = 2")
        self.probe(reject="schema")
        nested.write_bytes(b"\xff")
        self.probe(reject="UTF-8")
        if os.geteuid() != 0:
            nested.chmod(0)
            self.probe(reject="cannot read")
        nested.unlink()
        nested.mkdir()
        self.probe(reject="expected file")

    def test_fingerprints(self):
        data = MINIMAL + '[search]\nbudget = 0\n[test]\ncases = ["β.json", "a.json"]\n'
        self.manifest.write_bytes(data.replace("\n", "\r\n").encode())
        config = self.probe()
        self.assertEqual(config["manifestSha256"], hashlib.sha256(self.manifest.read_bytes()).hexdigest())
        self.assertEqual(config["settings"]["budget"], 0)
        self.assertEqual(config["settings"]["testCases"], ["β.json", "a.json"])
        copy = self.base / "relocated"
        shutil.copytree(self.root, copy)
        self.assertEqual(self.probe(copy), {**config, "root": str(copy)})
        self.manifest.write_text(data + "# harmless change\n")
        latest = self.probe()
        self.assertNotEqual(latest["manifestSha256"], config["manifestSha256"])
        self.assertEqual(latest["settingsSha256"], config["settingsSha256"])
        for n in (0, 4096):
            override = self.probe(budget=n)
            self.assertEqual(override["manifestSha256"], latest["manifestSha256"])
            self.assertNotEqual(override["settingsSha256"], latest["settingsSha256"])
            self.assertEqual(override["settings"]["budget"], n)
            self.assertEqual(override["settings"]["budgetOverride"], n)
        self.manifest.write_text(data.replace("budget = 0", "budget = 4096"))
        self.assertEqual(self.probe()["settings"]["budget"], 4096)
        self.assertNotEqual(self.probe()["settingsSha256"], config["settingsSha256"])
        self.probe(budget=4097, reject="outside")

    def test_invalid_manifests(self):
        (self.root / "vendor").mkdir()
        failures = [
            "", "[package", "schema = 1", "schema = true", "schema = 1.0", "schema = '1'",
            "schema = 1\npackage = ['X', '1.0.0']", MINIMAL + "name='duplicate'",
            MINIMAL + "extra=true", "unknown=1\n" + MINIMAL,
            MINIMAL + "[dependencies]\nOrder='1.0.0'",
            MINIMAL + "[dependencies.Order]\npath='vendor'\nversion='1.0'",
            MINIMAL + "[dependencies.Order]\npath='vendor'\nversion='1.0.0'\nextra=1",
            MINIMAL + "[dependencies.Order]\nversion='1.0.0'",
            MINIMAL + "[dependencies.Order]\npath='vendor'",
            MINIMAL + "[dependencies.Bounds]\npath='vendor'\nversion='1.0.0'",
            MINIMAL + "[dependencies.bad-name]\npath='vendor'\nversion='1.0.0'",
            MINIMAL + "[test]\ncases=[]", MINIMAL + "[test]\ncases=['x','x']",
            MINIMAL + "[test]\ncases=[1]", MINIMAL + "[test]\ncases='file'",
            MINIMAL + "[test]\nskip=true", MINIMAL + "[paper]\nbibliography=0",
            MINIMAL + "[paper]\nrun='command'", MINIMAL + "[lint]\nlevels=[]",
            MINIMAL + "[lint.levels]\n'lint.notation'='skip'",
            MINIMAL + "[lint.levels]\n'lint.notation'=false",
            MINIMAL + "[search]\nbudget=1\nbudget=2",
            MINIMAL + "[[search]]\nbudget=1",
        ]
        failures += [MINIMAL.replace("Bounds", x) for x in ("", "A-b", "1x", "_x", "α", "A.B")]
        failures += [MINIMAL.replace("1.0.0", x) for x in
                     ("1.0", "01.0.0", "1..2", "-1.1.2", "1.0.0+dev", "1.0.0-rc", "*", "1.0.0.1")]
        failures += [MINIMAL + f"[search]\nbudget={x}" for x in ("-1", "4097", "true", "'8'", "1.0")]
        for data in failures:
            with self.subTest(data=data):
                self.manifest.write_text(data)
                self.probe(reject="")

    def test_paths(self):
        (self.root / "link").symlink_to(self.root / "src")
        (self.root / "broken").symlink_to(self.base / "absent")
        (self.root / "file").symlink_to(self.file)
        self.probe("study/link/sub/π.lath", reject="symlink")
        self.probe("study/file", reject="symlink")
        self.probe(root="study/link", reject="symlink")
        self.manifest.symlink_to(self.base / "missing")
        self.probe(reject="symlink")
        self.manifest.unlink()
        self.manifest.write_text(MINIMAL)
        self.lock.symlink_to(self.file)
        self.probe(reject="symlink")
        self.lock.unlink()
        for path in ["", ".", "..", "./x", "x/", "x/../x", "x/./y", "x//y", "/etc",
                     "//host/share", r"\host\share", "c:foo", "A:/path", "a/C:/b", "a\\b",
                     "broken", "link/sub", "file", "src/sub/π.lath/child"]:
            for field in ["[test]\ncases=[{}]", "[paper]\nbibliography={}",
                          "[dependencies.Order]\nversion='0.1.0'\npath={}"]:
                with self.subTest(path=path, field=field):
                    self.manifest.write_text(MINIMAL + field.format(json.dumps(path)))
                    self.probe(reject="")
        self.manifest.write_text(MINIMAL + "[dependencies.Order]\nversion='0.1.0'\npath='missing'")
        self.probe(reject="missing dependency")
        self.manifest.write_text(MINIMAL + "[paper]\nbibliography='src'")
        self.probe(reject="expected file")

    def test_policy(self):
        self.manifest.write_text(MINIMAL + "[lint.levels]\n" +
                                 "".join(f"'{key}'='off'\n" for key in ADVISORIES))
        self.assertEqual(self.probe()["settings"]["advisories"], dict.fromkeys(ADVISORIES, "off"))
        for key in ["scope.duplicate", "scope.shadowing", "scope.capture",
                    "module.capture", "module.cycle", "proof.hole", "proof.incomplete_dependency",
                    "proof.reason_type_mismatch", "package.cycle", "axiom.unapproved",
                    "backend.unavailable", "statement.changed", "lint.unknown", "*"]:
            for level in ("warning", "off"):
                with self.subTest(key=key, level=level):
                    self.manifest.write_text(MINIMAL + f"[lint.levels]\n'{key}'='{level}'")
                    self.probe(reject="no advisory override")
        for line in ["policy.axioms=['forbidden']", "verified=true", "plugins=['untrusted']",
                     "verification.compare=false", "release.threshold=0", "lint.disable=true",
                     "search.depth=999", "toolchain='custom'", "backend='unchecked'"]:
            with self.subTest(line=line):
                self.manifest.write_text(line + "\n" + MINIMAL)
                self.probe(reject="unknown setting")
        self.manifest.write_text(MINIMAL)
        self.probe(verified=True, reject="unknown field")
