"""Synthetic public controls. No live cgroup, performance result or proof verdict."""

from dataclasses import replace
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import cold
from benchmarks.performance import GIB, Observation, summarize_workload


class ColdTests(unittest.TestCase):
    def setUp(self):
        self.group = Path(self.enterContext(TemporaryDirectory()))
        self.data = {
            "cgroup.events": "populated 0\nfrozen 0\n",
            "memory.peak": "1234\n",
            "memory.events": "high 0\nmax 0\noom 0\noom_kill 0\n",
            "memory.stat": "anon 0\nfile 123\nkernel 99\n",
        }
        for name, body in self.data.items():
            (self.group / name).write_text(body)

    def test_accounting_requires_a_complete_idle_leaf(self):
        result = cold.memory(self.group)
        self.assertEqual(result["peakBytes"], 1234)
        self.assertEqual(result["exitStats"], {"anon": 0, "file": 123, "kernel": 99})
        for name, text in self.data.items():
            file = self.group / name
            file.unlink()
            with self.assertRaises(FileNotFoundError):
                cold.memory(self.group)
            for invalid in ["", text + text, "bad", "0", "1.5", "-1", "１"]:
                file.write_text(invalid)
                with self.subTest(name=name, invalid=invalid), self.assertRaises(ValueError):
                    cold.memory(self.group)
            file.write_text(text)
        for name in ("cgroup.events", "memory.events"):
            for field in (["populated"] if name == "cgroup.events" else ["high", "max", "oom", "oom_kill"]):
                path = self.group / name
                path.write_text(self.data[name].replace(field + " 0", field + " 1"))
                with self.subTest(field=field), self.assertRaises(ValueError):
                    cold.memory(self.group)
                path.write_text(self.data[name])

    def test_refuse_bad_delegation_and_machine_without_launch(self):
        for location in (self.group, cold.CGROUP):
            with self.assertRaises(ValueError):
                cold.delegation(location)
        report = {"obstacles": ["read-only accounting"]}
        out = self.group / "report"
        with patch.object(cold, "probe", return_value=report), patch.object(cold, "sample") as run:
            with self.assertRaisesRegex(ValueError, "Unqualified machine"):
                cold.run(self.group, self.group, out)
            run.assert_not_called()
            with self.assertRaises(FileExistsError):
                cold.run(self.group, self.group, out)
        self.assertEqual(json.loads((out / "probe.json").read_text()), report)
        self.assertEqual(list(out.iterdir()), [out / "probe.json"])

    def test_failed_child_still_leaves_raw_output(self):
        # A plain file observes the child's write. This exercises the
        # launch path and error handling only, never kernel accounting.
        (self.group / "cgroup.procs").touch()
        stub = self.group / "failure"
        stub.write_text("#!/bin/sh\necho failed >&2\necho partial\nexit 1\n")
        stub.chmod(0o700)
        row = {}
        raw = self.group / "sample.json"
        with self.assertRaisesRegex(ValueError, "verification failed"):
            cold.sample(stub, self.group, self.group, raw, row)
        self.assertEqual((self.group / "cgroup.procs").read_bytes(), b"0")
        self.assertEqual(raw.read_bytes(), b"partial\n")
        self.assertEqual(raw.with_suffix(".stderr").read_bytes(), b"failed\n")
        self.assertEqual(row["exitCode"], 1)
        self.assertGreater(row["wallNs"], 0)
        self.assertEqual(row["memory"]["peakBytes"], 1234)
        self.assertNotIn("proofSha256", row)

    def test_deadline_and_busy_or_stale_leaf(self):
        with subprocess.Popen(["/bin/true"]) as proc:
            with self.assertRaises(subprocess.TimeoutExpired):
                cold.wait_for_exit(proc, cold.time.monotonic_ns() - 601_000_000_000)
        group = self.group / f"lath-cold-{cold.os.getpid()}-2"
        group.mkdir()
        with patch.object(cold, "delegation", return_value=self.group):
            with self.assertRaises(FileExistsError), cold.fresh_leaf(self.group, 2):
                self.fail("reused a leaf")
        self.assertTrue(group.is_dir())

    def test_incomplete_audit_and_changed_identity(self):
        frame = dict(command="verify", version=2, diagnostics=[], error=None, exitCode=0,
                     result={"verified": False}, id=None, identityReason=None,
                     revisions={cold.STRICT.name: cold.SOURCE}, snapshot=cold.SNAPSHOT)
        for change in [dict(snapshot="0" * 64), dict(command="check"), dict(exitCode=1),
                       dict(revisions={cold.STRICT.name: "1" * 64}), dict(id=1)]:
            with self.subTest(change=change), self.assertRaises((ValueError, AssertionError)):
                cold.validate(json.dumps({**frame, **change}))
        for verified in [True, False]:
            with self.assertRaises(AssertionError):
                cold.validate(json.dumps(dict(frame, result={"verified": verified})))
        with self.assertRaises(ValueError):
            cold.validate('{"id": null, "id": 1}')

    def test_exact_limits_and_no_incomplete_summary(self):
        rows = [Observation("cold", i, (6_000_000_000,), 4 * GIB, True) for i in range(30)]
        for bad in [rows[:-1], rows + [rows[0]], [replace(rows[0], checked=False), *rows[1:]]]:
            with self.assertRaises(ValueError):
                cold.finish(self.group, bad)
        output = self.group / "cold-summary.json"
        self.assertFalse(output.exists())
        with self.assertRaises(ValueError):
            summarize_workload("unknown", rows)
        cold.finish(self.group, rows)
        self.assertEqual(json.loads(output.read_text())["breaches"], [])
        over = self.group / "over"
        over.mkdir()
        rows[-1] = replace(rows[-1], peak_bytes=4 * GIB + 1, elapsed_ns=(6_000_000_001,))
        rows[-2] = replace(rows[-2], elapsed_ns=(6_000_000_001,))
        with self.assertRaisesRegex(ValueError, "limits exceeded"):
            cold.finish(over, rows)
        report = json.loads((over / output.name).read_text())
        self.assertCountEqual(report["breaches"], ["cold.memory", "cold.verify"])
        self.assertEqual(report["metrics"]["cold.verify"]["p95Ns"], 6_000_000_001)
