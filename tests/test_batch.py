"""Independent semantic and accounting controls for the public compiler workload."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import batch


class BatchTests(unittest.TestCase):
    def test_names_and_source_judgments(self):
        source = batch.batch()
        self.assertEqual(sha256(source.encode()).hexdigest(), batch.SOURCE)
        self.assertEqual(len(source.encode()), 8980)
        expected, original = batch.original()
        self.assertEqual(len(set(expected)), 100)
        self.assertEqual(original.count("theorem "), 100)
        self.assertEqual([d["name"] for d in batch.judgments(source)], expected)
        self.assertIn("fun k => (rfl : k = k)", original)
        self.assertIn("Eq.symm e", original)
        self.assertNotIn("sorry", original)

    def test_symmetry_must_reverse_the_local_equality(self):
        lemma = "lemma S\n  let x, y : ℝ\n  assume e : x = y\n  show y = x\nproof\n  by symmetry\nend\n"
        self.assertEqual(batch.judgments(lemma)[0]["state"], "pending")
        for mutant in (lemma.replace("y = x", "x = y"), lemma.replace("e : x = y", "e : y = x"),
                       lemma.replace("  assume e : x = y\n", ""), lemma.replace("e : x = y", "e : x ≤ y")):
            with self.subTest(mutant=mutant), self.assertRaises(ValueError):
                batch.judgments(mutant)

    def test_changed_emission_refused_before_lean(self):
        report = dict(revision=batch.SOURCE, unit=batch.UNIT, state="pending", verified=False,
                      diagnostics=[], resolution=dict(complete=True), first=None, second=None,
                      baseline=None, audit=None, emission=dict(names=batch.original()[0], code=""))
        with self.assertRaisesRegex(ValueError, "Changed batch emission"):
            batch.check_compilation(report, batch.batch())
        with self.assertRaises(ValueError):
            batch.check_compilation(dict(report, verified=True), batch.batch())

    def test_missing_clock_or_changed_result(self):
        result = {"proof": False}
        receipt = dict(workload="compile", elapsedNs=1, sourceSha256=batch.SOURCE,
                       serial=1, result=result)
        expected = sha256(b'{"proof":false}').hexdigest()
        self.assertEqual(batch.validate(json.dumps(receipt), "compile", 1, expected), (expected, 1))
        for change in [dict(elapsedNs=0), dict(elapsedNs=True), dict(elapsedNs=1.5),
                       dict(serial=True), dict(serial=2), dict(workload="parse"),
                       dict(sourceSha256="0" * 64), dict(result={"proof": 0}), dict(unexpected=None)]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                batch.validate(json.dumps({**receipt, **change}), "compile", 1, expected)
        with self.assertRaises(ValueError):
            batch.validate(json.dumps(receipt), "compile", 1)
        with self.assertRaises(ValueError):
            batch.validate(json.dumps(dict(receipt, workload="parse", serial=0)), "parse", 0)

    def test_refuse_unqualified_machine_before_building(self):
        with TemporaryDirectory() as temp, patch.object(batch.cold, "probe", return_value={
                "obstacles": ["accounting unavailable"]}), patch.object(batch.subprocess, "run") as run:
            for job in ("parse", "compile"):
                with self.assertRaisesRegex(ValueError, "Unqualified"):
                    batch.run(Path(temp), Path(temp) / job, job)
            run.assert_not_called()
