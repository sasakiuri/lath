"""Offline controls against all challenge signatures saved by RP09."""

from copy import deepcopy
from dataclasses import replace
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests.formal_audit import check_comparator, read_records
from tests.formal_candidate import lean_error
from tests.formal_interval import specification
from tests.formal_reference import ROOT
from tests.formal_results import BRIDGE, ESTIMATES, RESULTS, operands, proof_shape, statements
from tests.qualification_zeta_entry import BOUND_MISMATCH
from tools.formal_projects import ANTHROPIC, digest, require
from tools.formal_zeta import TARGETS, TOOLCHAIN


class BoundControl(unittest.TestCase):
    def test_changed_coefficient_must_fail_at_the_optimum_identity(self):
        diagnostic = (
            "Wrong.lean:27:263: error: Application type mismatch: The argument\n"
            "  optimumAtOne\nhas type\n  Zeta23.ThmD.cStar 1 = cMT\n"
            "but is expected to have type\n  Zeta23.ThmD.cStar 1 = cMT + 1\n"
            "in the application\n  congrArg\n    (fun c => ...)\n    optimumAtOne\n"
        )
        self.assertTrue(lean_error(diagnostic, BOUND_MISMATCH))
        for old, new in [("error:", "warning:"), ("cMT + 1", "cMT + 2"),
                         ("optimumAtOne", "other"), ("congrArg", "congrFun")]:
            self.assertFalse(lean_error(diagnostic.replace(old, new), BOUND_MISMATCH))
        self.assertFalse(lean_error("Wrong.lean:27:263: error: Type mismatch\n", BOUND_MISMATCH))


class ComparatorArguments(unittest.TestCase):
    def test_only_outer_separator_is_consumed(self):
        with tempfile.TemporaryDirectory() as folder:
            wrapper = Path(folder) / "checked wrapper"
            wrapper.write_text('#!/usr/bin/env bash\nprintf "%s\\\\0" "$@"\n')
            wrapper.chmod(0o700)

            def invoke(args):
                return subprocess.run([ROOT / "tests/zeta-landrun.sh", *args],
                                      env=dict(os.environ, LATH_ZETA_WRAPPER=str(wrapper)),
                                      capture_output=True)

            options = ["--best-effort", "--ro", "/", "--rw", "/dev", "-ldd", "-add-exec",
                       "--env", "PATH", "--rox", "/prefix with space", "--rwx", "/root/.lake"]
            child = ["/tools/lean4export", "Solution", "--", "first", "second"]
            good = invoke([*options, "--", *child])
            self.assertEqual(good.returncode, 0, good.stderr)
            self.assertEqual(good.stdout, b"".join(os.fsencode(arg) + b"\0"
                                                     for arg in options + child))
            for bad in [[], options, [*options, *child], ["--"], ["--", "--", "lake"],
                        ["--ro"], ["--env", "--", "lake"], ["--", ""],
                        ["-unrestricted-fs", "--", "lake"],
                        ["--unrestricted-fs", "--", "lake"], ["--new", "--", "lake"]]:
                with self.subTest(args=bad):
                    failed = invoke(bad)
                    self.assertEqual(failed.returncode, 2, failed.stderr)
                    self.assertEqual(failed.stdout, b"")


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

    def test_equality_transport(self):
        self.assertEqual(proof_shape(ESTIMATES[0]), ["Zeta23.thmA₁", "Zeta23.zetaEF"])
        for spec in ESTIMATES:
            body = proof_shape(spec)
            if spec.character:
                for _ in range(5):
                    self.assertEqual(body[0], "lambda")
                    body = body[2]
            if spec.coefficient in {"HD", "GD"}:
                self.assertEqual(body[0], "Eq.mp")
                congruence, motive, witness = body[1]
                self.assertEqual((congruence, witness), ("congrArg", "optimumAtOne"))
                self.assertEqual(motive[:2], ["lambda", "Real"])
                tree = motive[2]
                for binder in ("forall", "forall", "Exists", "lambda", "forall", "forall"):
                    self.assertEqual(tree[0], binder)
                    tree = tree[-1]
                self.assertEqual(tree[0], "LE.le")
                coefficient = tree[1][1][1]
                if spec.coefficient == "HD":
                    self.assertEqual(coefficient[2][2], 5)
                else:
                    self.assertEqual(coefficient[2][1], ["Inv.inv", 5])
                if spec.character:
                    self.assertEqual(tree[2][1][1], 8)
                body = body[2]
            if spec.character:
                self.assertEqual(body, ["Zeta23." + spec.support, 1, 0])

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
