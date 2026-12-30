"""Object resolution controls for the parity inventory."""

from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

from tools.parity_modules import closure, modules, sha


class ParityModules(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.first, self.second, source = (root / name for name in ("first", "second", "source"))
        self.sources = {"lean": source}
        self.libraries = (self.first, self.second)
        for folder in (self.first, self.second, source):
            (folder / "Lean").mkdir(parents=True)
        self.source = source / "Lean/Check.lean"
        self.source.write_text("import Init")
        self.object = self.second / "Lean/Check.olean"
        self.object.write_bytes(b"fixture")
        self.link = self.first / "Lean/Check.olean"
        self.reading = SimpleNamespace(modules={"Lean.Check": {"stored": 2}},
                                       artifacts={"Lean.Check": self.link})

    def read(self):
        return modules(self.reading, self.sources, self.libraries)["Lean.Check"]

    def test_overlay(self):
        self.link.symlink_to(self.object)
        observed = self.read()
        self.assertEqual(observed["source"], sha(self.source))
        self.assertEqual(observed["object"], sha(self.object))
        self.object.write_bytes(b"changed")
        self.assertNotEqual(observed, self.read())
        self.reading.artifacts["Lean.Check"] = self.object
        with self.assertRaisesRegex(ValueError, "Wrong object"):
            self.read()

    def test_missing_in_first_package(self):
        # Search stops at the directory even when the file only exists later.
        self.reading.artifacts["Lean.Check"] = self.object
        with self.assertRaisesRegex(ValueError, "Wrong object"):
            self.read()

    def test_wrong_target_and_missing_record(self):
        self.link.symlink_to(self.source)
        with self.assertRaisesRegex(ValueError, "Foreign artifact"):
            self.read()
        self.reading.artifacts.clear()
        with self.assertRaisesRegex(ValueError, "extra artifact"):
            self.read()

    def test_dependency_closure(self):
        graph = {"A": {"imports": ["B", "B"]}, "B": {"imports": []}}
        closure(graph, ["A"])
        with self.assertRaisesRegex(ValueError, "Unreachable"):
            closure(graph, ["B"])
        with self.assertRaisesRegex(ValueError, "Missing"):
            closure(graph, ["C"])
