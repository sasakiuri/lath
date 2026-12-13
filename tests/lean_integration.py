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

    def test_cross_language_audit(self):
        report = verify(
            BOUND,
            against=(EXAMPLES / "strict_bound.lean").read_text(),
            baseline_lean=True,
            expand="strict_bound",
        )
        self.assertTrue(report["verified"], report)
        self.assertIn("@Trans.trans", report["lean"]["expanded"])

    def test_definition_audit_does_not_capture_parameter(self):
        report = verify("define bump(bump : ℝ) = bump + 1", expand="bump")
        self.assertTrue(report["verified"], report)
        self.assertIn("Real → Real", report["lean"]["expanded"])

    def test_fill_two_holes_in_order(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "two.lath"
            source = BOUND.replace("by hab", "by ?first").replace("by hbc", "by ?last")
            path.write_text(source)
            first = edit(
                path,
                "strict_bound",
                "?first",
                FIX,
                apply=True,
                draft=True,
                expected=revision(source),
            )
            self.assertTrue(first["applied"], first)
            self.assertTrue(first["stepAudit"]["verified"])
            self.assertFalse(first["verified"])
            self.assertEqual(len(first["after"]["obligations"]), 1)
            second = edit(
                path,
                "strict_bound",
                "line:9",
                "< c  by hbc",
                apply=True,
                expected=first["after"]["revision"],
            )
            self.assertTrue(second["verified"], second)
            self.assertEqual(path.read_text(), BOUND)
