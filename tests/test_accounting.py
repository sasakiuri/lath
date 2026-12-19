"""Exercise the live helper and synthetic counters separately from kernel accounting."""

from contextlib import nullcontext
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from benchmarks import accounting as meter


class AccountingTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.rows = {}
        for phase, current in (("ready", 10), ("large", 74), ("release", 10), ("small", 18)):
            self.rows[phase] = dict(current=current << 20, pids=[100, 101])
            if phase in ("large", "small"):
                self.rows[phase].update(peakBytes=(current+1) << 20, stats=dict(anon=current << 20))
        self.lifetime = {"peakBytes": 76 << 20}

    def test_missing_charge_or_cumulative_reader(self):
        meter.check(self.rows, self.lifetime)
        for phase, key, value in (("large", "stats", {"anon": 1}), ("small", "stats", {"anon": 0}),
                                  ("small", "peakBytes", 75 << 20), ("large", "peakBytes", 73 << 20),
                                  ("large", "peakBytes", 77 << 20), ("small", "peakBytes", 17 << 20),
                                  ("release", "current", 18 << 20), ("ready", "current", True),
                                  ("large", "current", 60 << 20), ("small", "pids", [100, 102])):
            with self.subTest(phase=phase, key=key), self.assertRaises(ValueError):
                altered = deepcopy(self.rows)
                altered[phase][key] = value
                meter.check(altered, self.lifetime)
        with self.assertRaises(ValueError):
            meter.check(dict(reversed(self.rows.items())), self.lifetime)

    def test_live_descendant_with_synthetic_controller_files(self):
        # Private ordinary files provide controlled readings. Exercise the
        # actual parent, grandchild, handshake and per-window descriptors.
        group = self.root / "group"
        group.mkdir()
        (group / "cgroup.events").write_text("populated 1")
        (group / "memory.peak").write_text("0")
        request = meter.request

        def stage(proc, phase):
            reply = request(proc, phase)
            name, parent, child, size = reply.split()
            self.assertEqual((name, int(parent)), (phase, proc.pid))
            self.assertNotEqual(int(child), proc.pid)
            self.assertEqual(int(size), {"large": 64 << 20, "small": 8 << 20}.get(phase, 0))
            (group / "cgroup.procs").write_text(f"{child}\n{parent}\n")
            row = self.rows[phase]
            (group / "memory.current").write_text(str(row["current"]))
            if int(size):
                (group / "memory.peak").write_text(str(row["peakBytes"]))
                (group / "memory.stat").write_text(f"anon {row['current']}\nfile 1\nkernel 1\n")
            return reply

        self.enterContext(patch.object(meter, "request", stage))
        self.enterContext(patch.object(meter.cold, "fresh_leaf", return_value=nullcontext(group)))
        self.enterContext(patch.object(meter.cold, "child_placement", return_value=nullcontext({})))
        self.enterContext(patch.object(meter.cold, "memory", return_value=self.lifetime))
        meter.control(self.root, self.root, "fixture")
        record = json.loads((self.root / "accounting.json").read_bytes())
        self.assertIs(record["complete"], True)
        self.assertEqual(record["lifetime"], self.lifetime)
        self.assertEqual(record["phases"]["small"]["peakBytes"], 19 << 20)
        self.assertEqual((self.root / "accounting.stderr").read_bytes(), b"")

    def test_wrong_phase_and_process_tree(self):
        bad = subprocess.run(meter.ARGV, input=b"small\n", capture_output=True, timeout=10)
        self.assertEqual((bad.returncode, bad.stdout), (1, b""))
        (self.root / "cgroup.procs").write_text("56\n57\n")
        proc = SimpleNamespace(pid=56)
        for line in ("large 56 57 0", "ready 55 57 0", "ready 56 58 0", "ready 56 57 4"):
            with patch.object(meter, "request", return_value=line), self.assertRaises(ValueError):
                meter.observe(proc, self.root, "ready", 0)

    def test_failure_record_and_refusal(self):
        out = self.root / "refused"
        with patch.object(meter.cold, "probe", return_value={"obstacles": ["memory"]}), \
                patch.object(meter, "control") as control:
            with self.assertRaisesRegex(ValueError, "Unqualified"):
                meter.run(self.root, out)
            control.assert_not_called()
            with self.assertRaises(FileExistsError):
                meter.run(self.root, out)
        with patch.object(meter.cold, "fresh_leaf", side_effect=ValueError("used leaf")):
            with self.assertRaisesRegex(ValueError, "used leaf"):
                meter.control(self.root, self.root, "fixture")
        report = json.loads((self.root / "accounting.json").read_bytes())
        self.assertFalse(report["complete"])
        self.assertIn("used leaf", report["failure"])
