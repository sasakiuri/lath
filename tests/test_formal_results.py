"""Offline controls against all challenge signatures saved by RP09."""

from copy import deepcopy
from dataclasses import replace
from io import StringIO
import json
import unittest

from tests.formal_audit import check_comparator, read_records
from tests.formal_interval import specification
from tests.formal_reference import ROOT
from tests.formal_results import BRIDGE, ESTIMATES, RESULTS, operands, statements
from tools.formal_projects import ANTHROPIC, digest, require
from tools.formal_zeta import TARGETS, TOOLCHAIN


class ResultsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = ROOT / "docs/evidence"
        raw = (folder / "RP09-challenge.jsonl").read_bytes()
        record = json.loads((folder / "RP09-candidate.json").read_bytes())
        require(digest(raw) == record["commands"][1]["records"]["LathChallenge.jsonl"],
                "Foreign RP09 signatures")
        groups, cls.rows, graph = read_records(StringIO(raw.decode()))
        require(list(groups) == ["Challenge"] and not graph, "Unexpected reference context")

    def test_challenge(self):
        expected = statements(self.rows)
        self.assertEqual(tuple(expected), TARGETS)
        self.assertEqual(len({r["core"] for r in expected.values()}), 17)
        self.assertEqual(operands(ESTIMATES[0]), specification())
        self.assertEqual(operands(ESTIMATES[1]), specification(cumulative=True))
        self.assertEqual(sum(i.character for i in ESTIMATES), 6)
        self.assertEqual(sum(i.cumulative for i in ESTIMATES), 5)
        self.assertEqual(sum(i.coefficient in {"HD", "GD"} for i in ESTIMATES), 8)
        manuscript = RESULTS.source()
        self.assertEqual([line.split()[1] for line in manuscript.splitlines()
                          if line.startswith("theorem ")], [BRIDGE, *TARGETS])

    def test_comparator_protocol(self):
        project = replace(ANTHROPIC, targets=TARGETS, toolchain=TOOLCHAIN, nanoda=True,
                          solution="Solution", challenge="Challenge")
        exported = ("Nat, String, String.mk, Char, Quot, Quot.mk, Quot.lift, Quot.ind, "
                    + ", ".join(TARGETS) +
                    ", propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, "
                    "Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, "
                    "Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce")
        text = (f"Building Challenge\nExporting #[{exported}] from Challenge\n"
                f"Building Solution\nExporting #[{exported}] from Solution\n"
                "Running nanoda kernel on solution\nNanoda kernel accepts the solution\n"
                "Running Lean default kernel on solution.\nLean default kernel accepts the solution\n"
                "Your solution is okay!\n")
        self.assertEqual(check_comparator(project, text)["targets"], TARGETS)
        with self.assertRaisesRegex(ValueError, "changed export"):
            check_comparator(replace(project, toolchain=ANTHROPIC.toolchain), text)
        for old, new in [(TARGETS[-1] + ", ", ""), ("Nat, String", "String, Nat"),
                         ("Nanoda kernel", "nanoda kernel"), ("Your solution is okay!", ""),
                         ("Nanoda kernel", "nanoda kernel rejects\nNanoda kernel")]:
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "export|verdict"):
                check_comparator(project, text.replace(old, new, 1))

    def test_roster(self):
        for name in TARGETS:
            without = self.rows.copy()
            del without[name]
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Missing or reordered"):
                statements(without)
        with self.assertRaisesRegex(ValueError, "Missing or reordered"):
            statements(dict(reversed(list(self.rows.items()))))
        changed = self.rows.copy()
        changed[TARGETS[0]] = dict(changed[TARGETS[1]], name=TARGETS[0])
        with self.assertRaisesRegex(ValueError, "Changed count"):
            statements(changed)

    def test_altered_constant_and_binder(self):
        changed = deepcopy(self.rows)
        target = changed[TARGETS[16]]
        for node in target["typeExpr"]["nodes"]:
            if node.get("name") == "cMT":
                node["name"] = "foreign.cMT"
        deps = target["typeDependencies"]
        deps[deps.index("cMT")] = "foreign.cMT"
        with self.assertRaisesRegex(ValueError, "Changed count, bound or quantifier"):
            statements(changed)
        # The visible operands do not capture the implicit modulus. Its
        # binder kind must still affect the full typed comparison.
        changed = deepcopy(self.rows)
        graph = changed[TARGETS[11]]["typeExpr"]
        graph["nodes"][graph["root"]]["binderInfo"] = "Lean.BinderInfo.default"
        with self.assertRaisesRegex(ValueError, "Changed zeta23 Core statements"):
            statements(changed)
