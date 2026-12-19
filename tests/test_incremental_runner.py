"""Public failure controls for the A03 launcher, without any qualified observations."""

from contextlib import redirect_stderr
import io
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tests import qualification_incremental as suite


class IncrementalRunnerTests(unittest.TestCase):
    def test_shared_failure_is_never_retried(self):
        for error in (subprocess.TimeoutExpired(["test"], 900), AssertionError("missing result")):
            def run(target, names):
                if target == ["--lib"]:
                    return []
                raise error

            with self.subTest(error=type(error).__name__), patch.object(suite, "run", side_effect=run) as call:
                result = unittest.defaultTestLoader.loadTestsFromTestCase(suite.IncrementalTests).run(
                    unittest.TestResult())
                self.assertFalse(result.wasSuccessful())
                self.assertEqual(result.testsRun, 4)
                self.assertEqual(len(result.errors) + len(result.failures), 3)
                self.assertEqual([c.args[0] for c in call.call_args_list],
                                 [["--test", "incremental"], ["--lib"]])

    def test_fresh_invocation_and_exact_deadline(self):
        class Control(suite.IncrementalTests):
            pass

        successful = subprocess.CompletedProcess([], 0, "test check ... ok\n1 passed; 0 failed; 0 ignored\n", "")
        with patch.object(suite, "execute", return_value=successful) as command:
            self.assertEqual(suite.run(["--lib"], ["check"]), [])
            self.assertEqual(command.call_args.kwargs, {"timeout": 900})
            self.assertEqual(command.call_args.args[0], [
                "cargo", "test", "--locked", "--offline", "--release", "--features", "qualification",
                "--target-dir", "target/qualification-incremental",
                "--lib", "--", "--test-threads=1", "--show-output", "--exact", "check"])
        with patch.object(suite, "run", side_effect=[["first"], ["next"]]) as run:
            Control.setUpClass()
            self.assertEqual(Control.public_run(), ["first"])
            self.assertEqual(Control.public_run(), ["first"])
            Control.setUpClass()
            self.assertEqual(Control.public_run(), ["next"])
            self.assertEqual(run.call_count, 2)

    def test_integration_does_not_share_the_public_release_target(self):
        with TemporaryDirectory() as temp, patch.object(suite, "ROOT", Path(temp)), \
                patch.object(suite, "execute") as command:
            command.return_value = subprocess.CompletedProcess(
                [], 0, "test stream ... ok\n1 passed; 0 failed; 0 ignored\n", "")
            suite.run(["--test", "incremental"], ["stream"])
            args = command.call_args.args[0]
            self.assertEqual(args[args.index("--target-dir"):args.index("--")],
                             ["--target-dir", "target/qualification-incremental", "--test", "incremental"])
            command.reset_mock()
            target = Path(temp) / "target"
            (target / "release").mkdir(parents=True)
            (target / "qualification-incremental").symlink_to(target, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "Aliased"):
                suite.run(["--test", "incremental"], ["stream"])
            command.assert_not_called()

    def test_real_timeout_keeps_partial_output_and_stops_own_session(self):
        code = ("import os,signal; print(os.getpid(), os.getpgrp(), flush=True); "
                "os.write(2,b'control'); signal.pause()")
        log = io.StringIO()
        with patch.object(suite.os, "killpg", wraps=os.killpg) as kill, redirect_stderr(log):
            with self.assertRaises(subprocess.TimeoutExpired) as failure:
                suite.execute([sys.executable, "-c", code], 2)
        pid, group = map(int, failure.exception.stdout.split())
        self.assertEqual(pid, group)
        self.assertNotEqual(group, os.getpgrp())
        kill.assert_called_once_with(group, signal.SIGKILL)
        self.assertIn("control", log.getvalue())
        self.assertIn(str(pid), log.getvalue())
        with self.assertRaises(ChildProcessError):
            os.waitpid(pid, os.WNOHANG)

    def test_normal_exit_is_preserved(self):
        proc = suite.execute([sys.executable, "-c", "print('partial'); raise SystemExit(7)"], 10)
        self.assertEqual((proc.returncode, proc.stdout, proc.stderr), (7, "partial\n", ""))
