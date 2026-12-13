"""Transport and agent protocol checks, with no external Lean installation."""

import io
import json
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic, sleep
from unittest.mock import Mock, patch

from lath.backend import BackendError, LeanWorker
from lath.check import revision
from lath.server import respond, serve
from lath.verify import roundtrip, verify
from tests.test_check import BOUND, MISTAKE

INFO = {
    "leanVersion": "4.19.0",
    "imports": ["Mathlib.Data.Real.Basic"],
    "trustLevel": 0,
    "methods": ["capabilities", "verify"],
    "features": ["collectAxioms", "typeExpr", "bodyExpr", "instances", "expand", "search"],
    "timingsNs": {"imports": 1},
}


def simulated(reply):
    return (sys.executable, "-u", "-c", "import sys, time, json\ninput()\n" + reply)


def evidence():
    return {
        "status": "accepted",
        "axioms": {"strict_bound": []},
        "unapproved": {"strict_bound": []},
        "auxiliaries": [],
        "auxiliaryEvidence": [],
        "search": {},
        "expansions": {},
        "timingsNs": {"audit": 1, "search": 1, "elaboration": 1},
        "declarations": [
            {
                "name": "strict_bound",
                "type": "test",
                "kind": "theorem",
                "levelParams": [],
                "dependencies": ["True", "True.intro"],
                "instances": {"typeExpr": [], "bodyExpr": []},
                "imports": ["Mathlib.Data.Real.Basic"],
                "axioms": [],
                "bodyExpr": {
                    "nodes": [{"kind": "const", "name": "True.intro", "levels": []}],
                    "root": 0,
                },
                "typeExpr": {
                    "nodes": [{"kind": "const", "name": "True", "levels": []}],
                    "root": 0,
                },
            }
        ],
        "diagnostics": [],
    }


class BackendTests(unittest.TestCase):
    @patch("lath.backend.secrets.randbits", return_value=0)
    def test_handshake_and_mismatched_frames(self, _random):
        for line in [
            '{"version":2,"id":2,"result":{}}',
            '{"version":2,"id":1,"result":{}}',
            '{"version":2,"id":true,"result":{}}',
            '{"version":2,"id":1,"result":{},"error":{}}',
            '{"version":2,"id":1,"id":1,"result":{}}',
            "no JSON",
            json.dumps({"version": 1, "id": 1, "result": INFO}),
            json.dumps({"version": 2, "id": 1, "result": {**INFO, "verified": True}}),
            json.dumps({"version": 2, "id": 1, "result": {**INFO, "trustLevel": 1}}),
            json.dumps({"version": 2, "id": 1, "result": {**INFO, "trustLevel": False}}),
            json.dumps({"version": 2, "id": 1, "result": {**INFO, "features": []}}),
            json.dumps({"version": 2, "id": 1, "result": {**INFO, "leanVersion": "different"}}),
        ]:
            with self.subTest(line=line), LeanWorker(command=simulated(f"print({line!r})")) as w:
                report = verify(BOUND, backend=w)
                self.assertFalse(report["verified"])
                self.assertEqual(report["lean"]["status"], "unavailable")
                with self.assertRaisesRegex(BackendError, "ended"):
                    w.request("capabilities", {})

    def test_timeout_and_explicit_cancellation(self):
        with LeanWorker(timeout=0.1, command=simulated("time.sleep(30)")) as w:
            with self.assertRaises(BackendError) as failure:
                w.request("capabilities", {})
            self.assertEqual(failure.exception.code, "timeout")
        with TemporaryDirectory() as folder, ThreadPoolExecutor(1) as pool:
            marker = Path(folder) / "started"
            cmd = simulated(
                f"from pathlib import Path\nPath({str(marker)!r}).touch()\ntime.sleep(30)"
            )
            with LeanWorker(command=cmd, timeout=10) as w:
                running = pool.submit(w.request, "capabilities", {})
                deadline = monotonic() + 5
                while not marker.exists() and monotonic() < deadline:
                    sleep(0.01)
                w.cancel()
                with self.assertRaises(BackendError) as failure:
                    running.result(timeout=4)
                self.assertEqual(failure.exception.code, "cancelled")

    def test_reject_incomplete_and_untrusted_audits(self):
        backend = Mock()
        for change in [
            {"axioms": {}},
            {"declarations": []},
            {"diagnostics": [{"severity": "error"}]},
            {"unapproved": {}, "axioms": {"strict_bound": ["sorryAx"]}},
            {"status": "unknown"},
            {"expansions": {"other": "wrong"}},
        ]:
            with self.subTest(change=change):
                backend.request.return_value = {**evidence(), **change}
                self.assertFalse(verify(BOUND, backend=backend)["verified"])
        backend.request.return_value = evidence()
        self.assertFalse(verify(BOUND, expand="strict_bound", backend=backend)["verified"])
        self.assertTrue(verify(BOUND, backend=backend)["verified"])
        code = backend.request.call_args.args[1]["code"]
        self.assertIn("example : ∀ a : ℝ", code)
        self.assertNotIn("#print", code)

    def test_different_core_fails_even_for_same_source(self):
        backend = Mock()
        first, second = evidence(), evidence()
        second["declarations"][0]["typeExpr"]["nodes"][0]["name"] = "other"
        second["declarations"][0]["dependencies"] = ["True.intro", "other"]
        backend.request.side_effect = [first, second]
        result = roundtrip(BOUND, backend=backend)
        self.assertTrue(result["statementPreserved"])
        self.assertFalse(result["corePreserved"])
        self.assertFalse(result["verified"])

    def test_invalid_expression_graphs_cannot_certify_a_roundtrip(self):
        backend = Mock()
        atom = {"kind": "const", "name": "True", "levels": []}
        for node in (
            {"kind": "garbage"},
            {"kind": "const"},
            {**atom, "levels": [{"max": ["zero"]}]},
            {"kind": "app", "function": 0, "argument": 1},
            {"kind": "app", "function": 2, "argument": 0},
            {"kind": "app", "function": False, "argument": 0},
            {"kind": "bvar", "index": -1},
        ):
            with self.subTest(node=node):
                raw = evidence()
                raw["declarations"][0]["typeExpr"] = {"root": 1, "nodes": [atom, node]}
                backend.request.return_value = raw
                result = roundtrip(BOUND, backend=backend)
                self.assertEqual(result["before"]["lean"]["status"], "audit_failed")
                self.assertIsNone(result["corePreserved"])
                self.assertFalse(result["verified"])

    def test_expansion_requires_a_valid_body_graph(self):
        backend = Mock()
        raw = evidence()
        raw["expansions"] = {"strict_bound": "proof"}
        raw["declarations"][0]["dependencies"] = ["True", "f"]
        body = raw["declarations"][0]["bodyExpr"] = {
            "root": 1,
            "nodes": [
                {"kind": "const", "name": "f", "levels": [{"succ": "zero"}]},
                {
                    "kind": "app", "function": 0, "argument": 0,
                    "binderInfo": "Lean.BinderInfo.default",
                },
            ],
        }
        backend.request.return_value = raw
        self.assertTrue(verify(BOUND, expand="strict_bound", backend=backend)["verified"])
        body["nodes"][1]["argument"] = -1
        self.assertFalse(verify(BOUND, expand="strict_bound", backend=backend)["verified"])

    def test_duplicate_search_names_share_a_single_budget(self):
        backend = Mock()
        raw = evidence()
        raw["search"] = {
            "strict_bound": {
                "declaration": "strict_bound", "work": 32, "budget": 512,
                "status": "unresolved", "target": "a < c", "context": [], "candidates": [],
            }
        }
        backend.request.return_value = raw
        result = verify(BOUND, search=("strict_bound", "strict_bound"), backend=backend)
        self.assertTrue(result["verified"])
        self.assertEqual(backend.request.call_args.args[1]["search"], ["strict_bound"])


class AgentServerTests(unittest.TestCase):
    def test_invalid_failure_evidence_cannot_break_baseline_comparison(self):
        worker = Mock()
        packet = json.dumps(
            {
                "version": 1,
                "id": 1,
                "method": "verify",
                "params": {"source": BOUND, "against": BOUND},
            }
        )
        diagnostic = {"severity": "error", "message": "failed", "line": 1, "column": 1}
        for status in ("rejected", "audit_failed"):
            for fields in (
                {"axioms": []},
                {"axioms": {"strict_bound": [{}]}},
                {"diagnostics": [{**diagnostic, "line": False}]},
            ):
                with self.subTest(status=status, fields=fields):
                    worker.request.return_value = {
                        "status": status,
                        "diagnostics": [diagnostic],
                        **fields,
                    }
                    result = respond(worker, packet)["result"]
                    self.assertFalse(result["verified"])
                    self.assertEqual(result["lean"]["status"], "audit_failed")
                    self.assertIsNone(result["axiomDelta"])
            worker.request.return_value = {"status": status, "diagnostics": [diagnostic]}
            self.assertEqual(respond(worker, packet)["result"]["lean"], worker.request.return_value)

    def test_error_recovery_and_open_obligation(self):
        packet = {
            "version": 1,
            "id": 42,
            "method": "ir",
            "params": {"source": BOUND.replace("by hab", "by ?p")},
        }
        messages = [
            "{",
            json.dumps({**packet, "version": 2}),
            json.dumps({**packet, "id": True}),
            json.dumps({**packet, "method": "apply"}),
            json.dumps({**packet, "params": {"source": 42}}),
            json.dumps({**packet, "params": {"source": "theorem bad"}}),
            json.dumps(packet),
        ]
        out = io.StringIO()
        self.assertEqual(serve(messages, out), 0)
        *errors, ok = [json.loads(s) for s in out.getvalue().splitlines()]
        self.assertEqual(
            [e["error"]["code"] for e in errors],
            [
                "parse_error",
                "unsupported_version",
                "invalid_request",
                "method_not_found",
                "invalid_params",
                "syntax.unsupported",
            ],
        )
        self.assertFalse(ok["result"]["verified"])
        self.assertEqual(ok["result"]["obligations"][0]["ref"], "strict_bound.s1")

    def test_try_is_revision_locked_and_preserves_the_claim(self):
        worker = Mock()
        worker.request.return_value = evidence()
        params = {"source": MISTAKE, "declaration": "strict_bound", "step": "s1"}

        def call(method, **more):
            return respond(
                worker,
                json.dumps({"version": 1, "id": 1, "method": method, "params": {**params, **more}}),
            )

        query = call("search")["result"]
        self.assertEqual(query["goal"], "a < b")
        replacement = "a ≤ b  by hab"
        self.assertEqual(
            call("try", replacement=replacement, revision=revision(BOUND))["error"]["code"],
            "edit.conflict",
        )
        self.assertIn(
            "error", call("try", replacement="assume h : a < b", revision=query["revision"])
        )
        worker.request.assert_not_called()
        result = call("try", replacement=replacement, revision=query["revision"])["result"]
        self.assertTrue(result["verified"])
        self.assertFalse(result["applied"])
        self.assertEqual(result["source"], BOUND)
        self.assertTrue(result["after"]["statementPreserved"])
