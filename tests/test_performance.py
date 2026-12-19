"""Boundary checks for the public performance reducer. No measured data."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from benchmarks.performance import GIB, MS, Observation, read_limit, summarize


# Independent transcription of the section C quotas, in milliseconds.
GROUPS = (
    ("cold", 30, (6000,)), ("worker", 30, (15000, 17000)),
    ("warm", 100, (600,)), ("edit", 100, (750,)),
    ("parse", 100, (100,)), ("compile", 100, (1000,)),
    ("local", 100, (25,)), ("semantic", 100, (500,)),
    ("forward", 100, (100,)), ("reverse", 100, (1000,)),
    ("project", 20, (180000,)), ("leaf", 100, (2000,)),
    ("dependency", 100, (45000,)),
)


def controls():
    for name, count, limits in GROUPS:
        peak = (8 if name in ("project", "leaf", "dependency") else 4) * GIB
        for index in range(count):
            yield Observation(name, index, tuple(n * MS for n in limits), peak, True)


class PerformanceTests(unittest.TestCase):
    def setUp(self):
        self.rows = list(controls())

    def test_exact_inventory_and_cutoffs(self):
        self.assertEqual(len(self.rows), 1080)
        metrics, breaches = summarize(self.rows)
        self.assertEqual(len(metrics), 14)
        self.assertEqual(sum(m["count"] for m in metrics.values()), 1110)
        self.assertEqual(breaches, [])
        over = [replace(row, elapsed_ns=tuple(n + 1 for n in row.elapsed_ns),
                        peak_bytes=row.peak_bytes + 1) for row in self.rows]
        _, issues = summarize(over)
        self.assertCountEqual(issues, [*metrics, *(g[0] + ".memory" for g in GROUPS)])

    def test_rank_and_tree_peak(self):
        for name, rank, metric in (("cold", 29, "verify"), ("local", 95, "lookup"),
                                   ("project", 19, "full")):
            start = next(i for i, x in enumerate(self.rows) if x.workload == name)
            count = sum(x.workload == name for x in self.rows)
            for j in range(count):
                row = self.rows[start+j]
                self.rows[start+j] = replace(row, elapsed_ns=(count - j,))
            self.rows[start] = replace(self.rows[start], peak_bytes=self.rows[start].peak_bytes + 1)
            metrics, issues = summarize(self.rows)
            values = metrics[name + "." + metric]
            self.assertEqual(values["p95Ns"], rank)
            self.assertEqual(values["medianNs"], (count + 1) / 2)
            self.assertIn(name + ".memory", issues)

    def test_missing_duplicate_reordered_and_unchecked_samples(self):
        for bad in (self.rows[:-1], self.rows + [None], self.rows[1:],
                    [self.rows[0], *self.rows], self.rows[::-1]):
            with self.assertRaises(ValueError):
                summarize(bad)
        for change in (dict(checked=False), dict(checked=1), dict(index=False),
                       dict(elapsed_ns=(2, 1)), dict(elapsed_ns=(1,)), dict(elapsed_ns=()),
                       dict(elapsed_ns=(True, 2)), dict(elapsed_ns=(0, 2)),
                       dict(peak_bytes=0), dict(peak_bytes=1.5)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                rows = self.rows.copy()
                rows[30] = replace(rows[30], **change)
                summarize(rows)

    def test_unreadable_controller_is_unknown(self):
        with TemporaryDirectory() as name:
            path = Path(name) / "memory.max"
            self.assertIsNone(read_limit(path))
            path.write_bytes(b"\xff")
            self.assertIsNone(read_limit(path))
            path.write_bytes(b"max\n")
            self.assertEqual(read_limit(path), "max")
