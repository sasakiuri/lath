"""Run explicitly after building Mathlib.Data.Real.Basic. Requires a real Lean."""

import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from lath.check import revision
from lath.editor import edit
from lath.verify import ROOT, roundtrip, verify
from tests.test_check import BOUND, DEPENDENT, MISTAKE
from tests.test_editor import FIX
from tests.test_import import DIRECT
from tests.test_syntax import EXAMPLES


class LeanTests(unittest.TestCase):
    def test_roundtrips(self):
        for example in sorted(EXAMPLES.glob("*.*")):
            with self.subTest(example=example):
                report = roundtrip(example.read_text(), lean=example.suffix == ".lean")
                self.assertTrue(report["verified"], report)
                self.assertTrue(report["textPreserved"])
                self.assertTrue(report["axiomsPreserved"])
                self.assertEqual(report["after"]["obligations"], [])

    def test_amended_claim_passes_lean_but_fails_task(self):
        changed = MISTAKE.replace("hab : a ≤ b", "hab : a < b")
        report = verify(changed, against=BOUND)
        self.assertEqual(report["lean"]["status"], "accepted", report)
        self.assertFalse(report["statementPreserved"])
        self.assertFalse(report["verified"])

    def test_direct_proof_preserves_the_comments(self):
        result = roundtrip(DIRECT, lean=True)
        self.assertTrue(result["verified"], result)
        self.assertTrue(result["commentsPreserved"])
        self.assertFalse(result["textPreserved"])

    def test_counterexamples(self):
        subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", "tests/Counterexamples.lean"],
            cwd=ROOT,
            check=True,
            timeout=90,
        )

    def test_changed_definition_body(self):
        original = "define bump(x : ℝ) = x + 1"
        report = verify("define bump(x : ℝ) = x", against=original)
        self.assertEqual(report["lean"]["status"], "accepted", report)
        self.assertFalse(report["definitionsPreserved"])
        self.assertFalse(report["verified"])

    def test_dependency(self):
        report = verify(DEPENDENT)
        self.assertTrue(report["verified"], report)
        self.assertEqual(report["declarations"][1]["dependencies"], ["helper"])
        self.assertEqual(set(report["lean"]["axioms"]), {"strict_bound", "helper"})

    def test_repair(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "mistake.lath"
            path.write_text(MISTAKE)
            preview = edit(path, "strict_bound", "s1", FIX)
            self.assertTrue(preview["verified"], preview)
            self.assertEqual(path.read_text(), MISTAKE)
            change = edit(path, "strict_bound", "s1", FIX, apply=True, expected=revision(MISTAKE))
            self.assertTrue(change["applied"], change)
            self.assertEqual(path.read_text(), BOUND)
