"""Adversarial controls for public worker inputs, evidence and memory windows."""

from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import cold, resident
from benchmarks.performance import GIB, Observation, PLAN


class ResidentTests(unittest.TestCase):
    def setUp(self):
        self.group = Path(self.enterContext(TemporaryDirectory()))

    def test_edit_chain(self):
        original = cold.STRICT.read_bytes().decode()
        alternate = original.replace("by hab", "by auto")
        self.assertEqual(resident.service.digest(original), cold.SOURCE)
        self.assertEqual(resident.service.digest(alternate), resident.ALTERNATE)
        for job in ("warm", "edit"):
            previous = original
            for index in range(-1, 100):
                frame = resident.request(job, index)
                params = frame["params"]
                self.assertEqual((frame["version"], frame["id"]), (2, index + 2))
                self.assertEqual((params["source"], params["unit"]), (previous, "strict_bound.lath"))
                if index < 0 or job == "warm":
                    self.assertEqual(frame["method"], "verify")
                    continue
                self.assertEqual(frame["method"], "try")
                self.assertEqual(params["revision"], resident.service.digest(previous))
                self.assertEqual((params["declaration"], params["step"]), ("strict_bound", "s1"))
                replacement = "a ≤ b  by " + ("hab" if index % 2 else "auto")
                self.assertEqual(params["replacement"], replacement)
                previous = previous.replace("a ≤ b  by " + ("auto" if index % 2 else "hab"), replacement)
                self.assertEqual(previous, original if index % 2 else alternate)
            self.assertEqual(previous, original)

    def test_require_new_endpoint_ids(self):
        proof = dict(first={"request": {"id": 2}}, second={"request": {"id": 3}},
                     revision=cold.SOURCE, diagnostics=[])
        with patch.object(resident.commands.ToolchainTests, "checked", return_value=cold.PROOF):
            self.assertEqual(resident.check_exchange(proof, cold.SOURCE, 1), 3)
            for bad in [2, 3, 4]:
                with self.assertRaises(ValueError):
                    resident.check_exchange(proof, cold.SOURCE, bad)
            for bad in [1, 2, False, 3.0]:
                with self.assertRaises(ValueError):
                    resident.check_exchange(dict(proof, second={"request": {"id": bad}}), cold.SOURCE, 1)
            with self.assertRaises(ValueError):
                resident.check_exchange(proof, resident.ALTERNATE, 1)

    def test_fresh_descriptor_for_each_window(self):
        # Ordinary files only. Simulate the values of two reset windows.
        events = self.group / "cgroup.events"
        events.write_text("populated 0\n")
        peak = self.group / "memory.peak"
        peak.write_text("9")
        stats = self.group / "memory.stat"
        stats.write_text("anon 1\nfile 0\nkernel 1\n")
        with self.assertRaises(ValueError), resident.peak_window(self.group, {}):
            self.fail("vacant group")
        events.write_text("populated 1\n")
        for value in (8, 3):
            row = {}
            with resident.peak_window(self.group, row):
                self.assertEqual(peak.read_bytes(), b"0")
                peak.write_text(str(value))
            self.assertEqual(row["peakBytes"], value)
        with self.assertRaises(ValueError), resident.peak_window(self.group, {}):
            pass
        peak.unlink()
        with self.assertRaises(FileNotFoundError), resident.peak_window(self.group, {}):
            self.fail("missing accounting")

    def test_resident_memory_never_ignores_the_lifetime_peak(self):
        job = next(job for job in PLAN if job.name == "edit")
        rows = [Observation("edit", index, (750_000_000,), 4 * GIB, True) for index in range(100)]
        windows = [dict(peakBytes=4 * GIB, stats=dict(anon=1, file=0, kernel=1)) for _ in range(101)]
        resident.check_lifetime(job, rows, {"peakBytes": 4 * GIB}, windows)
        for bad in [4 * GIB + 1, 4 * GIB - 1, 4.0 * GIB, True, None]:
            with self.assertRaises(ValueError):
                resident.check_lifetime(job, rows, {"peakBytes": bad}, windows)
        for broken in [windows[:-1], windows + [windows[0]], [dict(windows[0], peakBytes=4 * GIB + 1),
                                                             *windows[1:]]]:
            with self.assertRaises(ValueError):
                resident.check_lifetime(job, rows, {"peakBytes": 4 * GIB}, broken)
        rows[1] = replace(rows[1], peak_bytes=4 * GIB + 1)
        with self.assertRaises(ValueError):
            resident.check_lifetime(job, rows, {"peakBytes": 4 * GIB}, windows)

    def test_fail_without_launch_when_accounting_is_unavailable(self):
        with patch.object(cold, "probe", return_value={"obstacles": ["accounting"]}), \
                patch.object(resident.subprocess, "Popen") as proc:
            for job in ("edit", "warm"):
                dest = self.group / job
                with self.assertRaisesRegex(ValueError, "Unqualified"):
                    resident.run(self.group, self.group, dest, job)
                self.assertEqual(json.loads((dest / "probe.json").read_bytes())["obstacles"], ["accounting"])
            proc.assert_not_called()
