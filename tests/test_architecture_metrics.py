"""Test stage isolation and failure handling without requiring Lean."""

import json
import unittest
from statistics import median
from unittest.mock import call, patch

from benchmarks.architecture import EXAMPLE, IMPORT, LEAN, ROOT, benchmark

LATH_SOURCE = (ROOT / f"{EXAMPLE}.lath").read_text(encoding="utf-8")
LEAN_SOURCE = (ROOT / f"{EXAMPLE}.lean").read_text(encoding="utf-8")


def fake_command(args, source=""):
    if "to-lean" in args:
        return LEAN_SOURCE
    if "--version" in args:
        return args[0] + " version\n"
    return ""


def accepted(*axioms):
    return {"verified": True, "lean": {"axioms": {"strict_bound": list(axioms)}}}


class ArchitectureMetricsTests(unittest.TestCase):
    def test_positive_repeats(self):
        with self.assertRaises(ValueError):
            benchmark(0)

    @patch("benchmarks.architecture.command")
    @patch("benchmarks.architecture.verify")
    def test_local_only(self, verify, command):
        report = benchmark(2, local_only=True)
        command.assert_not_called()
        verify.assert_not_called()
        self.assertNotIn("estimatedImportOverheadNs", report)
        self.assertEqual(report["localProofTerm"], "lt_of_le_of_lt hab hbc")
        self.assertEqual(
            set(report["stages"]),
            {
                "parseLathAst",
                "parseLeanAst",
                "localAnalysis",
                "candidates",
                "searchWithTerm",
                "renderLean",
                "renderLath",
                "lathToLean",
                "leanToLath",
            },
        )
        for stage in report["stages"].values():
            self.assertEqual(len(stage["samplesNs"]), 2)
            self.assertEqual(stage["medianNs"], median(stage["samplesNs"]))
        json.dumps(report)

    @patch("benchmarks.architecture.command", side_effect=fake_command)
    @patch("benchmarks.architecture.verify", return_value=accepted())
    def test_controls_and_repeated_edits(self, verify, command):
        report = benchmark(3)
        command.assert_has_calls([call(LEAN)] * 3 + [call(LEAN, IMPORT + "\n")] * 3)
        self.assertEqual(report["environment"]["lean"], "lean version")
        stages = report["stages"]
        self.assertEqual(
            report["estimatedImportOverheadNs"],
            stages["lakeLeanMathlib"]["medianNs"] - stages["lakeLeanEmpty"]["medianNs"],
        )
        self.assertTrue(all(len(stage["samplesNs"]) == 3 for stage in stages.values()))
        edited = LATH_SOURCE.replace("by hab", "by auto")
        self.assertEqual(
            verify.call_args_list,
            [call(LATH_SOURCE, against=None)] * 3
            + [call(text, against=LATH_SOURCE) for text in (edited, LATH_SOURCE, edited)],
        )

    @patch("benchmarks.architecture.command", side_effect=fake_command)
    @patch("benchmarks.architecture.verify")
    def test_no_results_for_failed_verification_or_changed_axioms(self, verify, command):
        verify.return_value = {"verified": False, "lean": {"status": "unavailable"}}
        with self.assertRaisesRegex(RuntimeError, "unavailable"):
            benchmark(1)
        verify.side_effect = [accepted(), accepted("Classical.choice")]
        with self.assertRaisesRegex(RuntimeError, "editAndReverify"):
            benchmark(1)
