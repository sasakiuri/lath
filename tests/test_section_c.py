"""Synthetic boundary tests only. Never create measurements or score a machine."""

from dataclasses import asdict, replace
from itertools import islice
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import performance, section_c as suite
from tests.test_performance import controls


def synthetic(folder, job, observations, profile=None):
    # Transcribe the different driver layouts independently of the reader.
    folder.mkdir()
    name = job.name
    metrics, breaches = performance.summarize_workload(name, observations)
    suite.save(folder / f"{name}-summary.json", dict(workload=name, metrics=metrics, breaches=breaches))
    suite.save(folder / "environment.json", dict(workload=name, commit="fixture"))
    suite.save(folder / "probe.json", profile or {})
    cold = name in ("cold", "worker", "project")
    count = 0 if cold else (2 if name == "semantic" else 1)
    if not cold:
        suite.save(folder / "exit.json", dict(exitCode=0, stderrSha256="stderr"))
        suite.save(folder / "lifetime.json", dict(peakBytes=observations[0].peak_bytes))
    rows = []
    for i in range(-count, job.samples):
        obs = observations[max(i, 0)]
        row = dict(checked=True)
        elapsed = obs.elapsed_ns[0]
        if cold:
            row.update(memory=dict(peakBytes=obs.peak_bytes), stdoutSha256="out", stderrSha256="err")
            if name == "worker":
                row.update(handshakeNs=elapsed, firstNs=obs.elapsed_ns[1])
            else:
                row.update(wallNs=elapsed)
        else:
            row.update(warmup=i == -1, peakBytes=obs.peak_bytes, stats=dict(anon=1, file=0, kernel=1))
            if name in ("leaf", "dependency"):
                row.update(index=i, responseSha256="reply", serialSha256="clean", verificationNs=elapsed,
                           serialMemory={"peakBytes": obs.peak_bytes})
            elif name in ("warm", "edit"):
                row.update(index=i, requestSha256="in", responseSha256="out", wallNs=elapsed)
            elif name == "semantic":
                row.update(serial=i+1, requestSha256="in", responseSha256="out", searchNs=elapsed)
            elif name in ("forward", "reverse"):
                row.update(serial=i+1, rawSha256="raw", conversionNs=elapsed)
            else:
                row.update(serial=i+1, rawSha256="raw", elapsedNs=elapsed)
        if i >= 0:
            row.update(asdict(obs))
        rows.append(row)
    store(folder, rows)
    return rows


def store(folder, rows):
    (folder / "samples.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))


class SeriesTests(unittest.TestCase):
    def synthetic_accounting(self, parent, output, commit):
        self.assertEqual(commit, "fixture")
        suite.save(output / "accounting.json", {"synthetic": True})
        (output / "accounting.stderr").touch(exist_ok=False)

    def test_cpu_quota_and_hardware_threads(self):
        cores = [["0", str(i)] for i in range(4)]
        for quota in ("max 100000", "400000 100000", "500000 100000"):
            self.assertFalse(performance.cpu_obstacles(quota, cores))
        for quota in ("max", "0 0", "max 0", "399999 100000", None, "x y", "4 1 9"):
            self.assertTrue(performance.cpu_obstacles(quota, cores))
        for machine in (cores[:3], [*cores, cores[0]], [*cores[:3], ["00", "02"]],
                        [*cores[:3], [None, "3"]], [*cores[:3], ["0", "-1"]]):
            self.assertTrue(performance.cpu_obstacles("max 100000", machine))

    def test_all_layouts_compare_with_live_rows(self):
        with TemporaryDirectory() as temp:
            sequence = controls()
            for job in performance.PLAN:
                rows = list(islice(sequence, job.samples))
                folder = Path(temp) / job.name
                raw = synthetic(folder, job, rows)
                files = suite.confirm(job, rows, folder, "fixture", {})
                self.assertIn("00.stderr" if job.name in suite.COLD else "process.stderr", files)
                if job.name == "semantic":
                    self.assertIn("capabilities.request", files)
                    self.assertIn("100.json", files)
                if job.name == "dependency":
                    self.assertEqual(files["100-serial.jsonl"], "clean")
                for bad in (raw[:-1], raw + [raw[-1]], [dict(raw[0], checked=1), *raw[1:]],
                            [*raw[:-1], dict(raw[-1], elapsed_ns=[False])],
                            [*raw[:-1], dict(raw[-1], failure="timeout")], raw[::-1]):
                    store(folder, bad)
                    with self.assertRaises((ValueError, KeyError)):
                        suite.confirm(job, rows, folder, "fixture", {})
                store(folder, raw)
                with self.assertRaises(ValueError):
                    suite.confirm(job, rows, folder, "changed", {})
                with self.assertRaises(ValueError):
                    suite.confirm(job, [replace(r, peak_bytes=r.peak_bytes+1) for r in rows],
                                  folder, "fixture", {})
            self.assertIsNone(next(sequence, None))

    def test_untimed_windows_still_need_consistent_peaks_and_counters(self):
        with TemporaryDirectory() as temp:
            for job in performance.PLAN:
                if job.name in ("cold", "worker", "project"):
                    continue
                folder = Path(temp) / job.name
                rows = [r for r in controls() if r.workload == job.name]
                raw = synthetic(folder, job, rows)
                for pos in range(2 if job.name == "semantic" else 1):
                    with self.subTest(workload=job.name, position=pos):
                        original = raw[pos]
                        for peak in (None, False, 0, original["peakBytes"] + 1):
                            raw[pos] = dict(original, peakBytes=peak)
                            store(folder, raw)
                            with self.assertRaisesRegex(ValueError, "memory window"):
                                suite.confirm(job, rows, folder, "fixture", {})
                        for stats in (None, {"anon": 1}, dict(anon=0, file=True, kernel=1),
                                      dict(anon=1, file=0, kernel=-1)):
                            raw[pos] = dict(original, stats=stats)
                            store(folder, raw)
                            with self.assertRaisesRegex(ValueError, "memory statistics"):
                                suite.confirm(job, rows, folder, "fixture", {})
                        raw[pos] = original

    def test_dispatch_exact_sequence(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            for job in performance.PLAN:
                name = job.name
                driver = dict(cold="cold", worker="cold", warm="resident", edit="resident",
                              parse="batch", compile="batch", local="batch", semantic="semantic",
                              forward="translation", reverse="translation", project="project",
                              leaf="linked", dependency="linked")[name]
                with patch.object(getattr(suite, driver), "run", return_value=name) as call:
                    self.assertEqual(suite.dispatch(name, root, root, root / name), name)
                    call.assert_called_once()
                    self.assertIn(root / name, call.call_args.args)
            with self.assertRaises(ValueError):
                suite.dispatch("extra", root, root, root)

    def test_stop_on_first_failure_and_never_overwrite(self):
        with TemporaryDirectory() as temp, patch.object(suite.cold, "probe", return_value={"obstacles": []}), \
                patch.object(suite.cold, "delegation"), patch.object(suite.cold, "clean_revision",
                return_value="fixture"), patch.object(suite.cold, "inventory", return_value={}), \
                patch.object(suite, "dispatch", side_effect=ValueError("failed sample")) as dispatch:
            root = Path(temp)
            output = root / "test"
            self.enterContext(patch.object(suite.accounting, "control", self.synthetic_accounting))
            with self.assertRaisesRegex(ValueError, "failed sample"):
                suite.run(root, root, output)
            with self.assertRaises(FileExistsError):
                suite.run(root, root, output)
            dispatch.assert_called_once()
            self.assertFalse((output / "summary.json").exists())
            self.assertIs(suite.read(output / "progress.jsonl")["complete"], False)

    def test_no_collection_or_inventory_links(self):
        with TemporaryDirectory() as temp, patch.object(suite.cold, "probe",
                return_value={"obstacles": ["CPU"]}), patch.object(suite, "dispatch") as dispatch:
            root = Path(temp)
            with self.assertRaisesRegex(ValueError, "CPU"):
                suite.run(root, root, root / "refused")
            dispatch.assert_not_called()
            (root / "link").symlink_to(root / "refused/probe.json")
            with self.assertRaises(ValueError):
                suite.inventory(root)

    def test_complete_synthetic_order_and_late_tampering(self):
        # No observations or artifacts leave this unit test.
        profile = {"obstacles": [], "fixture": True}
        for tamper in ("warm/lifetime.json", "cold/00.json", "leaf/000-serial.stderr", "extra", None):
            sequence = controls()
            order = []

            def collect(name, prefix, parent, output):
                job = performance.PLAN[len(order)]
                self.assertEqual(name, job.name)
                order.append(name)
                observations = list(islice(sequence, job.samples))
                raw = synthetic(output, job, observations, profile)
                pin = sha256(b"fixture").hexdigest()
                for position, row in enumerate(raw):
                    for key in row:
                        if key.endswith("Sha256"):
                            row[key] = pin
                    index = position + job.samples - len(raw)
                    for path in suite.trace(name, index, row):
                        (output / path).write_bytes(b"fixture")
                store(output, raw)
                if name not in suite.COLD:
                    (output / "process.stderr").write_bytes(b"")
                    (output / "exit.json").write_text(json.dumps(
                        dict(exitCode=0, stderrSha256=sha256(b"").hexdigest())))
                for key in suite.supporting(job):
                    path = output / key
                    if not path.exists():
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.write_bytes(b"" if key.endswith(".stderr") else b"fixture")
                if tamper and name == "dependency":
                    (output.parent / tamper).write_bytes(b"changed")
                return observations

            with TemporaryDirectory() as temp, patch.object(suite.accounting, "control", self.synthetic_accounting), \
                    patch.object(suite.cold, "probe", return_value=profile), \
                    patch.object(suite.cold, "delegation"), patch.object(suite.cold, "clean_revision",
                    return_value="fixture"), patch.object(suite.cold, "inventory", return_value={}), \
                    patch.object(suite, "dispatch", side_effect=collect):
                root = Path(temp)
                output = root / "fixture"
                if tamper:
                    with self.assertRaisesRegex(ValueError, "Changed raw"):
                        suite.run(root, root, output)
                    self.assertFalse((output / "summary.json").exists())
                else:
                    suite.run(root, root, output)
                    result = suite.read(output / "summary.json")
                    self.assertEqual(len(result["metrics"]), 14)
                    self.assertEqual(result["observations"], 1080)
                    indexed = suite.read(output / "checksums.json")
                    self.assertEqual(indexed["summary.json"], suite.digest(output / "summary.json"))
                self.assertEqual(order, [job.name for job in performance.PLAN])

    def test_no_dispatch_on_bad_peak_control(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            output = root / "series"
            self.enterContext(patch.object(suite.cold, "probe", return_value={"obstacles": []}))
            self.enterContext(patch.object(suite.cold, "delegation"))
            self.enterContext(patch.object(suite.cold, "clean_revision", return_value="fixture"))
            self.enterContext(patch.object(suite.cold, "inventory", return_value={}))
            self.enterContext(patch.object(suite.accounting, "control", side_effect=ValueError("peak")))
            dispatch = self.enterContext(patch.object(suite, "dispatch"))
            with self.assertRaisesRegex(ValueError, "peak"):
                suite.run(root, root, output)
            dispatch.assert_not_called()
            self.assertFalse((output / "progress.jsonl").exists())

    def test_expected_control_records_and_missing_serial_memory(self):
        sizes = {"cold": 4, "worker": 34, "warm": 6, "edit": 6, "parse": 7,
                 "compile": 7, "local": 7, "semantic": 6, "forward": 10, "reverse": 10,
                 "project": 34, "leaf": 158, "dependency": 158}
        for job in performance.PLAN:
            self.assertEqual(len(suite.supporting(job)), sizes[job.name])
        with TemporaryDirectory() as temp:
            folder = Path(temp) / "leaf"
            job = next(job for job in performance.PLAN if job.name == "leaf")
            rows = [r for r in controls() if r.workload == job.name]
            raw = synthetic(folder, job, rows)
            for bad in (None, True, 0, (8 << 30) + 1):
                raw[0]["serialMemory"]["peakBytes"] = bad
                store(folder, raw)
                with self.assertRaisesRegex(ValueError, "serial memory"):
                    suite.confirm(job, rows, folder, "fixture", {})
            paths = suite.supporting(job)
            self.assertTrue({"original/reference-00.lean", "alternate/reference-09.json",
                             "lock-4.stderr", "100-serial.stderr", "instrumentation.json"} <= paths)
            for name in paths:
                path = folder / name
                path.parent.mkdir(exist_ok=True, parents=True)
                if not path.exists():
                    path.write_bytes(b"" if name.endswith(".stderr") else b"record")
            suite.supporting_hashes(job, folder)
            for name in ("original/reference-00.lean", "100-serial.stderr"):
                path = folder / name
                content = path.read_bytes()
                path.unlink()
                with self.assertRaises(ValueError):
                    suite.supporting_hashes(job, folder)
                path.write_bytes(b"" if content else b"unexpected")
                with self.assertRaises(ValueError):
                    suite.supporting_hashes(job, folder)
                path.write_bytes(content)
            (folder / "alias").hardlink_to(folder / "lifetime.json")
            with self.assertRaises(ValueError):
                suite.inventory(folder)
