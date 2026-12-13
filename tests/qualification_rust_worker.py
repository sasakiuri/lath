"""R03 differential and lifecycle controls for the locked Linux Rust worker."""

import json
import subprocess
import unittest

from lath.backend import ALLOWED, ROOT, LeanWorker, checked_result
from lath.verify import verify

PROBE = ROOT / "target/release/examples/worker_probe"
EXPECTED_CASES = {
    "evidence::tests::checks_auxiliary_ownership",
    "evidence::tests::checks_closed_graphs_and_instances",
    "evidence::tests::checks_diagnostics_and_search",
    "evidence::tests::pins_capabilities_and_requests",
    "evidence::tests::rejects_partial_and_unauthorized_audits",
    "worker::tests::cancellation_and_timeout_close_the_process",
    "worker::tests::rejects_bad_frames_and_replaces_the_session",
    "worker::tests::survives_one_hundred_fresh_process_restarts",
}
NAME = "twiceReal"


def expected_params(body):
    # Handwritten public fixture, independent of both source printers.
    return {
        "code": (
            "import Mathlib.Data.Real.Basic\n\n"
            f"noncomputable def twiceReal (x : ℝ) : ℝ := {body}\n\n"
            f"example (x : ℝ) : _root_.twiceReal x = {body} := rfl\n"
        ),
        "names": [NAME],
        "expand": [NAME],
        "search": [],
        "budget": 512,
    }


class QualificationRustWorkerTests(unittest.TestCase):
    def test_live_restart_and_python_agreement(self):
        run = subprocess.run(
            [PROBE], cwd=ROOT, capture_output=True, check=True, timeout=300
        )
        before, changed, replay = json.loads(run.stdout)
        self.assertNotEqual(before["request"]["id"], changed["request"]["id"])
        self.assertEqual(changed["request"]["id"] + 1, replay["request"]["id"])
        self.assertEqual(before["request"]["params"], replay["request"]["params"])
        self.assertEqual(before["result"]["declarations"], replay["result"]["declarations"])
        first = before["result"]["declarations"][0]
        second = changed["result"]["declarations"][0]
        self.assertEqual(first["typeExpr"], second["typeExpr"])
        self.assertNotEqual(first["bodyExpr"], second["bodyExpr"])
        self.assertEqual(before["result"]["auxiliaries"], ["twiceReal._proof_1"])
        self.assertEqual(changed["result"]["auxiliaries"], [])
        with LeanWorker() as worker:
            for row, body in ((before, "2 * x"), (changed, "x + 1"), (replay, "2 * x")):
                request = row["request"]
                self.assertEqual((request["version"], request["method"]), (2, "verify"))
                self.assertEqual(request["params"], expected_params(body))
                actual = checked_result(row["result"], [NAME], [NAME], ALLOWED)
                self.assertEqual(actual["status"], "accepted")
                reference = verify(f"define twiceReal(x : ℝ) = {body}", backend=worker)
                self.assertTrue(reference["verified"])
                # Exclude elapsed times only. Both results require valid timings.
                for field in actual.keys() - {"timingsNs"}:
                    self.assertEqual(actual[field], reference["lean"][field], field)

    def test_transport_faults_and_restarts(self):
        run = subprocess.run(
            [
                "cargo", "test", "--locked", "--offline", "--lib", "--",
                "--test-threads=1", "worker::tests::", "evidence::tests::",
            ],
            cwd=ROOT, text=True, capture_output=True, timeout=240,
        )
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
        outcomes = [line for line in run.stdout.splitlines() if line.startswith("test ")]
        self.assertEqual(
            sorted(line for line in outcomes if " ... " in line),
            sorted(f"test {test} ... ok" for test in EXPECTED_CASES),
        )
        self.assertIn("8 passed; 0 failed; 0 ignored", run.stdout)
