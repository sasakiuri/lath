"""Run explicitly after building Mathlib.Data.Real.Basic. Requires a real Lean."""

import os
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
    def test_full_closure_observer(self):
        # The helper appended to Inspect.lean must use the same module table
        # as the entry observer, including for proofs outside the target set.
        from tests.formal_inventory import CLOSURE, INSPECT, axiom_closures, edges

        prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                         cwd=ROOT, text=True).strip()
        with TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "Other.lean").write_text(
                "theorem unusedProof (n : Nat) : n = n := Eq.refl n\n"
            )
            (base / "Observe.lean").write_text(
                "import Other\n" + INSPECT.read_text() + "\n" + CLOSURE.read_text()
                + "\nrun_meta Lath.Reference.inspectAll #[`Other] `Challenge #[]\n"
            )
            for args in (["-o", "Other.olean", "Other.lean"], ["Observe.lean"]):
                process = subprocess.run([Path(prefix) / "bin/lean", *args], cwd=base,
                                         env=dict(os.environ, LEAN_PATH=str(base)),
                                         capture_output=True, text=True, timeout=120)
                self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
            with (base / "LathEdges.jsonl").open() as stream:
                graph, checked = edges(stream)
            self.assertEqual(set(checked), {"unusedProof"})
            self.assertEqual(graph["unusedProof"]["module"], "Other")
            self.assertIn("Eq.refl", graph["unusedProof"]["dependencies"])
            self.assertEqual(axiom_closures(graph, checked, "Challenge"),
                             {"unusedProof": []})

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
