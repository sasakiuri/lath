"""Public source-selection and substitution controls for the zeta entry point."""

from pathlib import Path
import tempfile
import unittest

from tools.formal_nonvanishing import (CHALLENGE, EXCLUDED, ROOT, SOLUTION, TARGET,
                                       closure, fingerprint, select)
from tools.formal_projects import OPENAI, blobs, git


class NonvanishingSources(unittest.TestCase):
    def test_inventory(self):
        foundation = ROOT + ".Foundation"
        graph = {SOLUTION: ["Init", "Init", foundation], foundation: ["Mathlib.Analysis.Complex.Basic"],
                 CHALLENGE: ["Init", "Init", "Mathlib"], **{n: [] for n in EXCLUDED}}
        self.assertEqual(closure(graph), {k: graph[k] for k in (SOLUTION, foundation)})
        self.assertNotIn(TARGET, OPENAI.targets)
        with self.assertRaisesRegex(ValueError, "Wrong nonvanishing project"):
            select(OPENAI, graph)
        for name in (CHALLENGE, OPENAI.solution, ROOT + ".Absent", "MathlibOther",
                     "PrimeNumberTheoremAnd.Other", "RellichKondrachov.Unknown"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unreviewed import"):
                closure({**graph, foundation: [name]})
        self.assertNotEqual(fingerprint(graph), fingerprint({**graph, SOLUTION: ["Init", foundation]}))
        self.assertNotEqual(fingerprint(graph), fingerprint({**graph, SOLUTION: [foundation, "Init", "Init"]}))

    def test_blobs(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            git(repo, "init", "-q")
            (repo / "lean").mkdir()
            expected = {"file name": b"b\x00\xff\r\n", "empty": b"", "x": "ℂ".encode()}
            for name, raw in expected.items():
                (repo / "lean" / name).write_bytes(raw)
            git(repo, "add", "lean")
            revision = git(repo, "write-tree").decode().strip()
            (repo / "lean/x").write_text("changed")
            self.assertEqual(dict(blobs(repo, revision, "lean", list(expected))), expected)
            for group in ([], ["x", "x"], ["empty", "bad\nx"], ["missing"], ["x", "../lean"]):
                with self.subTest(group=group), self.assertRaises(ValueError):
                    list(blobs(repo, revision, "lean", group))
