import json
import unittest
from copy import deepcopy
from pathlib import Path

from benchmarks.regression import compare

RESULTS = Path(__file__).resolve().parents[1] / "benchmarks" / "results"


class PerformanceChecks(unittest.TestCase):
    def test_stored_samples_and_synthetic_slowdown(self):
        for kind, key in (("worker", "workerEditAndReverify"), ("syntax", "rust")):
            baseline = json.loads((RESULTS / f"{kind}-34226e1.json").read_bytes())
            self.assertFalse(compare(baseline, baseline, 1)["slower"])
            current = deepcopy(baseline)
            timing = current.get("stages", current)[key]
            timing["samplesNs"] = [t * 2 for t in timing["samplesNs"]]
            timing["medianNs"] *= 2
            self.assertEqual(compare(baseline, current, 1.5)["slower"], [key])
            timing["samplesNs"].pop()
            with self.assertRaises(ValueError):
                compare(baseline, current, 1.5)

    def test_reject_noncomparable_measurements(self):
        baseline = json.loads((RESULTS / "worker-34226e1.json").read_bytes())
        for key in ("input", "axioms", "search", "repeats"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                compare(baseline, {**baseline, key: None}, 2)
        for ratio in (0, float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                compare(baseline, baseline, ratio)
