"""Deterministic checks for the paired benchmark without a running Lean process."""

import json
import unittest
from unittest.mock import patch

from benchmarks.worker import EXAMPLE, ROOT, benchmark
from lath.check import revision, statement
from lath.syntax import parse

SOURCE = (ROOT / f"{EXAMPLE}.lath").read_text(encoding="utf-8")
CLAIM = parse(SOURCE)[0].claim


def response(text, *, against, backend, search):
    lean = {"status": "accepted", "axioms": {CLAIM.name: ["propext"]}}
    if backend is not None:
        lean["timingsNs"] = {"elaboration": 5, "audit": 2, "search": 9}
    if search:
        lean["search"] = {
            CLAIM.name: {
                "status": "found",
                "work": 3,
                "budget": 32,
                "candidates": [{"lemma": "lt_of_le_of_lt", "metaChecked": True}],
            }
        }
    return {
        "verified": True,
        "statementPreserved": True,
        "revision": revision(text),
        "baselineRevision": revision(against or text),
        "declarations": [{"name": CLAIM.name, "statement": statement(CLAIM)}],
        "lean": lean,
    }


class WorkerMetricsTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch("benchmarks.worker.command", return_value="version"))
        self.enterContext(patch("benchmarks.worker.live_memory", return_value=[]))
        self.verify = self.enterContext(patch("benchmarks.worker.verify", side_effect=response))
        self.factory = self.enterContext(patch("benchmarks.worker.LeanWorker"))
        self.worker = self.factory.return_value.__enter__.return_value
        self.worker.request.return_value = {"timingsNs": {"imports": 42}}

    def test_matched_inputs_and_single_session(self):
        report = benchmark(3)
        json.dumps(report)
        self.factory.assert_called_once_with()
        self.worker.request.assert_called_once_with("capabilities", {})
        stages = report["stages"]
        self.assertEqual(stages["workerLaunch"]["reported"]["imports"]["samplesNs"], [42])
        self.assertEqual(stages["firstVerify"]["count"], 1)
        self.assertEqual(stages["mirExport"]["count"], 3)
        self.assertEqual(stages["workerVerify"]["reported"]["elaboration"]["count"], 3)
        self.assertNotIn("search", stages["workerVerify"]["reported"])
        self.assertEqual(stages["workerVerifyWithSearch"]["reported"]["search"]["medianNs"], 9)
        self.assertEqual(len(report["search"]), 3)
        calls = self.verify.call_args_list
        self.assertEqual(len(calls), 16)
        self.assertTrue(all(c.kwargs["backend"] is None for c in calls[:6]))
        self.assertTrue(all(c.kwargs["backend"] is self.worker for c in calls[6:]))
        self.assertTrue(all(not c.kwargs["search"] for c in calls[:-3]))
        self.assertTrue(all(c.kwargs["search"] == (CLAIM.name,) for c in calls[-3:]))
        auto = SOURCE.replace("by hab", "by auto")
        for group in (calls[:6], calls[7:13]):
            self.assertEqual([c.args[0] for c in group], [SOURCE] * 3 + [auto, SOURCE, auto])
            self.assertEqual([c.kwargs["against"] for c in group], [None] * 3 + [SOURCE] * 3)

    def test_rejects_changed_or_unverified_results(self):
        def alter(*args, **kwargs):
            result = response(*args, **kwargs)
            if kwargs["backend"] is not None:
                if field == "statement":
                    result["declarations"][0]["statement"] = "True"
                elif field == "axioms":
                    result["lean"]["axioms"][CLAIM.name] = []
                else:
                    result["verified"] = False
            return result

        self.verify.side_effect = alter
        for field in ("statement", "axioms", "verified"):
            with self.subTest(field=field), self.assertRaisesRegex(RuntimeError, "firstVerify"):
                benchmark(1)

    def test_invalid_count(self):
        with self.assertRaises(ValueError):
            benchmark(0)
        self.verify.assert_not_called()
