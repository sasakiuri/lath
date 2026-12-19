"""Public worker handshake controls. Never grant a verification verdict."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from benchmarks import cold, handshake


class HandshakeTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(TemporaryDirectory()))
        self.backend = dict(leanVersion="4.19.0", imports=["Mathlib.Data.Real.Basic"], trustLevel=0,
                            features=["collectAxioms", "expand", "bodyExpr", "typeExpr", "instances",
                                      "search"], methods=["capabilities", "verify"],
                            timingsNs={"imports": 42})
        self.reply = dict(command="capabilities", id=1, version=2, exitCode=0, diagnostics=[],
                          result={"methods": list(handshake.METHODS), "lean": self.backend},
                          error=None, snapshot=None, revisions=None, identityReason="no_source")

    def test_incomplete_handshake(self):
        self.assertEqual(handshake.capabilities(json.dumps(self.reply)), 42)
        for change in [dict(trustLevel=1), dict(trustLevel=False), dict(features=[]),
                       dict(leanVersion="4.20.0"), dict(methods=["verify"]), dict(imports=[]),
                       dict(timingsNs={}), dict(timingsNs={"imports": -1}),
                       dict(timingsNs={"imports": True}), dict(extra=True)]:
            reply = dict(self.reply, result={**self.reply["result"], "lean": {**self.backend, **change}})
            with self.subTest(change=change), self.assertRaises(ValueError):
                handshake.capabilities(json.dumps(reply))
        for change in [dict(id=2), dict(id=True), dict(command="verify"), dict(exitCode=1)]:
            with self.subTest(change=change), self.assertRaises((AssertionError, ValueError)):
                handshake.capabilities(json.dumps({**self.reply, **change}))

    def test_clock_and_transport(self):
        packets = handshake.requests(cold.STRICT)
        first, second = map(json.loads, packets)
        self.assertEqual(first, {"id": 1, "version": 2, "method": "capabilities", "params": {}})
        self.assertEqual(second, {"id": 2, "version": 2, "method": "verify",
                                  "params": {"source": cold.STRICT.read_text(),
                                             "unit": "strict_bound.lath"}})
        output = self.base / "answers"
        for program, ok in [
            ("read a; echo hello; read b; echo answer", True),
            ("read a; printf partial", False),
            ("read a; echo hello; read b; printf truncated", False),
        ]:
            with self.subTest(program=program), output.open("wb") as file:
                row = {}
                start = handshake.time.monotonic_ns()
                with subprocess.Popen(["/bin/sh", "-c", program], stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE) as proc:
                    if ok:
                        handshake.exchange(proc, packets, start, file, row)
                        self.assertGreater(row["handshakeNs"], 0)
                        self.assertGreaterEqual(row["firstNs"], row["handshakeNs"])
                        file.flush()
                        self.assertEqual(output.read_bytes(), b"hello\nanswer\n")
                    else:
                        with self.assertRaises(ValueError):
                            handshake.exchange(proc, packets, start, file, row)
                        self.assertNotIn("firstNs", row)
                    self.assertTrue(proc.stdin.closed)
                    self.assertEqual(proc.wait(timeout=5), 0)
