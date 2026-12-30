"""Exercise the two readings on a small fixture without a Lean installation."""

import json
from pathlib import Path
import tempfile
import unittest

from tools.parity_lean import observations


class ParityReadings(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.lean = Path(root.name)
        self.rows = []
        for family, ctor in (("Declaration", "thmDecl"), ("ConstantInfo", "thmInfo"),
                             ("Expr", "lit"), ("Level", "zero")):
            name = "Declaration" if family == "ConstantInfo" else family
            with (self.lean / f"{name}.lean").open("a") as out:
                out.write(f"inductive {family} where\n  | {ctor}\n  deriving Inhabited\n")
            self.rows.append(["constructor", f"Lean.{family}", f"Lean.{family}.{ctor}"])
        (self.lean / "Requests.lean").write_text(
            '  registerLspRequestHandler\n    "textDocument/hover"\n')
        self.rows.extend([
            ["request", "textDocument/hover"],
            ["builtin", "tactic", "intro", "Init"],
            ["registered", "term", "A.sum", "A", "A", "A"],
            ["active", "tactic", "intro", "Init"],
            ["scoped", "term", "A.sum", "A", "A"],
            ["module", "Init", "1", "/lib/Init.olean"],
            ["stored", "Init", "true", "thmInfo"],
            ["module", "A", "1", "/lib/A.olean", "Init"],
            ["shared", "A", "true", "Init"],
            ["loaded", "Init", "true", "thmInfo"],
            ["end"],
        ])

    def read(self, rows):
        return observations(map(json.dumps, rows), self.lean, {"true": ("Init", "thmInfo")})

    def test_agree(self):
        result = self.read(self.rows)
        self.assertEqual(result.artifacts["A"], Path("/lib/A.olean"))
        self.assertEqual(result.shared, [["A", "true", "Init"]])
        self.assertEqual(result.modules["Init"]["kinds"], {"thmInfo": 1})
        self.assertEqual(result.parsers["term", "A.sum", "A"], ("A", "A"))

    def test_missing_or_duplicate(self):
        for i, row in enumerate(self.rows):
            with self.subTest(row=row, change="duplicate"), self.assertRaises(ValueError):
                self.read(self.rows[:i] + [row] + self.rows[i:])
            with self.subTest(row=row, change="missing"), self.assertRaises(ValueError):
                self.read(self.rows[:i] + self.rows[i + 1:])

    def test_mismatched_origin_and_scope(self):
        for index, change in ((-2, ["loaded", "A", "true", "thmInfo"]),
                              (-3, ["shared", "Init", "true", "Init"]),
                              (6, ["registered", "term", "A.sum", "A", "B", "A"]),
                              (-4, ["module", "A", "1", "Init"]),
                              (4, ["stateful", "textDocument/hover"]),
                              (2, ["constructor", "Lean.Expr", "Lean.Expr.var"])):
            rows = self.rows.copy()
            rows[index] = change
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.read(rows)
