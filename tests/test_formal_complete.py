"""The complete rebuild gate must reject a contaminated root before Lake runs."""

from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from tests.formal_complete import checked_result, clean_root, compare_runs
from tests.formal_reference import workspace
from tools.formal_projects import digest


class CleanBuildTests(unittest.TestCase):
    def setUp(self):
        self.packages = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.project = SimpleNamespace(modules=("Library.Main", "Statement"),
                                       interfaces=("Statement",), challenge="Challenge")
        self.files = {"Library/Main.lean": b"original", "Statement.lean": b"interface",
                      "Challenge.lean": b"comparison", "lakefile.toml": b"project"}
        self.rendered = {"Library.Main": dict(original=digest(b"original"),
                                               emission=digest(b"candidate"), imports=["Statement"])}
        self.sources = {**self.files, "Library/Main.lean": b"candidate"}

    def check(self, path):
        return clean_root(path, self.packages, self.project, self.files, self.rendered)

    def test_exact_replacement_and_interface(self):
        with workspace(self.sources, self.packages) as root:
            receipt = self.check(root)
            self.assertEqual(receipt["generated"], ["Library.Main"])
            self.assertEqual(receipt["retained"], ["Statement"])
            self.assertEqual(receipt["files"]["Library/Main.lean"], digest(b"candidate"))
            self.rendered["Library.Main"]["imports"].append("Challenge")
            with self.assertRaisesRegex(ValueError, "Challenge dependency"):
                self.check(root)
            self.rendered.clear()
            with self.assertRaisesRegex(ValueError, "Incomplete replacement"):
                self.check(root)

    def test_stale_object_source_link_or_missing_file(self):
        for name, expected in (("Library/Main.olean", "Stale object"),
                               ("Hidden.lean", "Unexpected project input"),
                               ("Library/Main.lean", "Changed project input"),
                               ("lakefile.toml", "Changed project input")):
            with self.subTest(name=name), workspace({**self.sources, name: b"original"},
                                                     self.packages) as root:
                with self.assertRaisesRegex(ValueError, expected):
                    self.check(root)
        with workspace(self.sources, self.packages) as root:
            (root / "Hidden").symlink_to(self.packages)
            with self.assertRaisesRegex(ValueError, "Linked project input"):
                self.check(root)
        with workspace(self.sources, self.packages) as root:
            (root / "Hidden.lean").hardlink_to(root / "Library/Main.lean")
            with self.assertRaisesRegex(ValueError, "Unexpected project input"):
                self.check(root)
        files = self.sources.copy()
        files.pop("Library/Main.lean")
        with workspace(files, self.packages) as root:
            with self.assertRaisesRegex(ValueError, "Missing project input"):
                self.check(root)

    def test_original_cannot_be_relabelled(self):
        self.rendered["Library.Main"]["emission"] = digest(b"original")
        with workspace(self.files, self.packages) as root:
            with self.assertRaisesRegex(ValueError, "Original implementation"):
                self.check(root)

    def test_only_schedule_and_console_may_change(self):
        first = dict(version=1, task="X", lath="commit", upstream="pin", lock="lock",
                     allowedAxioms=[], reference="reference", baseline="baseline", staging={},
                     generated={}, retained=[], audit={}, library={}, comparator={}, boundary={},
                     originalHelpers={}, objects={}, built=["A", "B"],
                     commands=[dict(argv=["lake", "build"], exit=0, logSHA256="first")])
        second = deepcopy(first)
        second["built"].reverse()
        second["commands"][0]["logSHA256"] = "second"
        self.assertEqual(compare_runs(first, second), compare_runs(first, first))
        for key in checked_result(first):
            changed = deepcopy(second)
            if key == "inspections":
                changed["commands"][0]["exit"] = 1
            elif key == "built":
                changed[key].append("A")
            else:
                changed[key] = "foreign"
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Different clean builds"):
                compare_runs(first, changed)
