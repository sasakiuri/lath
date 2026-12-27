"""Positive control and deliberately invalid selections, observations and pins."""

import importlib
import io
import json
import subprocess
import sys
import unittest
from contextlib import redirect_stderr
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tools import qualify as q


class QualificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with redirect_stderr(io.StringIO()):
            cls.data = q.run("E01")
        cls.pin = q.digest(cls.data)

    def test_passing_control_and_cli(self):
        q.verify(self.data, "E01", self.pin)
        report = json.loads(self.data)
        manifest = report["manifest"]
        self.assertEqual(len(report["results"]), 6)
        self.assertEqual(manifest["binaries"]["python"], q.file_hash(Path(sys.executable)))
        for group in ("inputs", "policy"):
            self.assertTrue(manifest[group])
            for name, digest in manifest[group].items():
                self.assertEqual(digest, q.file_hash(q.ROOT / name))
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "report.json"
            path.write_bytes(self.data)
            cmd = [sys.executable, "tools/qualify.py", "verify", "E01", str(path)]
            for pin, code in ((self.pin, 0), ("", 2), ("0" * 64, 2)):
                run = subprocess.run([*cmd, pin], capture_output=True, cwd=q.ROOT)
                self.assertEqual(run.returncode, code, run.stderr)

    def test_registered_case_order_matches_discovery(self):
        def cases(suite):
            for item in suite:
                if isinstance(item, unittest.TestSuite):
                    yield from cases(item)
                else:
                    yield item.id()

        for key, spec in q.SUITES.items():
            with self.subTest(suite=key):
                loader = unittest.TestLoader()
                suite = loader.loadTestsFromModule(importlib.import_module(spec.module))
                self.assertFalse(loader.errors)
                self.assertTrue(spec.cases)
                self.assertEqual(list(cases(suite)), [f"{spec.module}.{c}" for c in spec.cases])

    def test_unknown_never_dispatches(self):
        with patch.object(q.importlib, "import_module") as load:
            for name in ("", "E01 ", "E01; echo ignored", "V01", "tests.test_check"):
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unknown"):
                    q.run(name)
            load.assert_not_called()

    def test_empty_partial_duplicate_and_wrong_cases(self):
        spec = q.SUITES["E01"]
        for cases, reason in (
            ((), "Empty"),
            (spec.cases[:-1], "incomplete"),
            (spec.cases * 2, "duplicate"),
            (spec.cases[::-1], "unexpected"),
        ):
            with self.subTest(cases=cases), patch.dict(q.SUITES, E01=replace(spec, cases=cases)):
                with redirect_stderr(io.StringIO()), self.assertRaisesRegex(ValueError, reason):
                    q.run("E01")
        with self.assertRaisesRegex(ValueError, "Empty"):
            q.execute(unittest.TestSuite(), [])

    def test_reordered_cases_stop_before_fixtures(self):
        started = []

        class Work(unittest.TestCase):
            @classmethod
            def setUpClass(cls):
                started.append("fixture")

            def test_first(self):
                started.append("first")

            def test_second(self):
                started.append("second")

        first, second = (Work(method) for method in ("test_first", "test_second"))
        suite = unittest.TestSuite([unittest.TestSuite([first]), unittest.TestSuite([second])])
        with self.assertRaisesRegex(ValueError, "unexpected test at position 1"):
            q.execute(suite, [second.id(), first.id()])
        self.assertEqual(started, [])
        with redirect_stderr(io.StringIO()):
            q.execute(suite, [first.id(), second.id()])
        self.assertEqual(started, ["fixture", "first", "second"])

    def test_failed_skipped_error_and_expected_failures(self):
        class Faults(unittest.TestCase):
            def test_fail(self):
                self.fail("deliberate rejection")

            def test_error(self):
                raise RuntimeError("broken fixture")

            def test_skipped(self):
                self.skipTest("missing dependency")

            def test_subtest_skipped(self):
                with self.subTest(seed=1):
                    self.skipTest("missing row")

            @unittest.expectedFailure
            def test_known_defect(self):
                self.fail("known defect")

            @unittest.expectedFailure
            def test_unexpected_success(self):
                pass

        for method in unittest.TestLoader().getTestCaseNames(Faults):
            case = Faults(method)
            with self.subTest(method=method), redirect_stderr(io.StringIO()):
                with self.assertRaisesRegex(ValueError, "Failing|Skipped"):
                    q.execute(unittest.TestSuite([case]), [case.id()])

    def test_stale_input_binary_policy_or_revision(self):
        for field in ("inputs", "binaries", "policy", "baseCommit", "environment", "cases"):
            doc = json.loads(self.data)
            del doc["manifest"][field]
            altered = q.encode(doc)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Stale"):
                q.verify(altered, "E01", q.digest(altered))

        changed = dict(q.manifest("E01"), baseCommit="0" * 40)
        with patch.object(q, "manifest", side_effect=[q.manifest("E01"), changed]):
            with redirect_stderr(io.StringIO()), self.assertRaisesRegex(ValueError, "Stale"):
                q.run("E01")

    def test_absent_empty_and_substituted_files(self):
        spec = q.SUITES["E01"]
        for path in ("missing.fixture", "tools", "tests/__init__.py", "../outside"):
            with self.subTest(path=path), patch.dict(q.SUITES, E01=replace(spec, inputs=(path,))):
                with self.assertRaises(ValueError):
                    q.run("E01")
        with patch.object(q, "file_hash", return_value="b" * 64):
            with self.assertRaisesRegex(ValueError, "changed qualification input"):
                q.verify(self.data, "E01", self.pin)

    def test_tampered_report_even_with_recomputed_result_hash(self):
        with self.assertRaisesRegex(ValueError, "digest"):
            q.verify(self.data + b" ", "E01", self.pin)
        for change in (
            lambda d: d.update(version=True),
            lambda d: d.update(unknown=1),
            lambda d: d.update(started="malformed"),
            lambda d: d.update(finished="2000-01-01T00:00:00.000000+00:00"),
            lambda d: d.update(verdict="failed"),
            lambda d: d["results"].clear(),
            lambda d: d["results"].pop(),
            lambda d: d["results"].reverse(),
            lambda d: d["results"][0].update(status="skipped"),
            lambda d: d["results"][0].update(status="failed"),
        ):
            doc = json.loads(self.data)
            change(doc)
            doc["resultsSha256"] = q.digest(q.encode(doc["results"]))
            altered = q.encode(doc)
            with self.subTest(change=change), self.assertRaises(ValueError):
                q.verify(altered, "E01", q.digest(altered))

    def test_duplicate_key_and_malformed_json(self):
        for data in (b'{"version": 0, ' + self.data[1:], self.data[:-3], b"null", b"\xff"):
            with self.assertRaises(ValueError):
                q.verify(data, "E01", q.digest(data))
