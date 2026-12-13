import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from lath.check import revision
from lath.editor import Conflict, edit, inspect_step, replace_step
from lath.model import ParseError
from tests.test_check import BOUND, DEPENDENT, LARGER, MISTAKE

FIX = "a ≤ b  by hab"


class EditorTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "draft.lath"
        self.path.write_text(MISTAKE)

    def test_context_and_search(self):
        hole = BOUND.replace("by hab", "by ?first")
        result = inspect_step(hole, "strict_bound", "?first", search=True)
        self.assertEqual(result["goal"], "a ≤ b")
        self.assertEqual(result["variables"], dict.fromkeys("abc", "ℝ"))
        self.assertEqual(result["assumptions"], {"hab": "a ≤ b", "hbc": "b < c"})
        self.assertEqual(result["obligations"][0]["step"], "s1")
        (candidate,) = result["candidates"]
        self.assertEqual(candidate["reference"], "hab")
        self.assertFalse(candidate["verified"])
        result = inspect_step(LARGER, "larger", "s1", search=True)
        self.assertEqual(result["candidates"][0]["reference"], "lt_add_one x")

    def test_one_line_only(self):
        annotated = (MISTAKE.replace("by hab", "by hab  -- keep me") + LARGER).replace("\n", "\r\n")
        corrected = replace_step(annotated, "strict_bound", "s1", FIX)
        self.assertEqual(corrected, annotated.replace("a < b  by", "a ≤ b  by"))
        for unsafe in ["", "assume hab : a < b", FIX + "\nend", FIX + "\r", FIX + "--"]:
            with self.subTest(unsafe=unsafe), self.assertRaises(ParseError):
                replace_step(annotated, "strict_bound", "s1", unsafe)

    def test_conflict(self):
        with self.assertRaises(Conflict):
            edit(self.path, "strict_bound", "s1", FIX, apply=True, expected=revision(BOUND))
        self.assertEqual(self.path.read_text(), MISTAKE)

    def test_failed_candidate_not_applied(self):
        result = edit(
            self.path, "strict_bound", "s1", "a ≤ b by hbc", apply=True, expected=revision(MISTAKE)
        )
        self.assertFalse(result["applied"])
        self.assertEqual(self.path.read_text(), MISTAKE)

    @patch("lath.verify._run_lean")
    def test_conflict_during_verification(self, run):
        def concurrent_change(code, doc):
            self.path.write_text("other writer")
            return {"status": "accepted", "axioms": {}, "unapproved": {}}

        run.side_effect = concurrent_change
        with self.assertRaises(Conflict):
            edit(self.path, "strict_bound", "s1", FIX, apply=True, expected=revision(MISTAKE))
        self.assertEqual(self.path.read_text(), "other writer")

    def test_invalidation(self):
        self.path.write_text(DEPENDENT.replace("by h\n", "by ?todo\n"))
        result = edit(self.path, "helper", "?todo", "x ≤ y by ?remaining")
        self.assertEqual(result["impacted"], ["helper", "strict_bound"])
        self.assertFalse(result["verified"])

    def test_cli_failure_codes(self):
        def run():
            return subprocess.run(
                [sys.executable, "-m", "lath", "verify", str(self.path)],
                text=True,
                check=False,
                capture_output=True,
            )

        failure = run()
        self.assertEqual(failure.returncode, 1)
        self.assertEqual(json.loads(failure.stdout)["diagnostics"][0]["step"], "s1")
        self.path.write_text("theorem unfinished")
        error = run()
        self.assertEqual(error.returncode, 2)
        self.assertEqual(json.loads(error.stderr)["source"]["line"], 2)

    def test_draft_cannot_retarget_another_hole(self):
        draft = BOUND.replace("by hbc", "by ?remaining")
        self.path.write_text(draft)
        report = edit(
            self.path,
            "strict_bound",
            "line:8",
            "a ≤ a by le_refl a",
            apply=True,
            draft=True,
            expected=revision(draft),
        )
        self.assertFalse(report["applied"])
        self.assertEqual(self.path.read_text(), draft)
