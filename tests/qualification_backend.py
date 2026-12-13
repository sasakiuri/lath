"""Public K01 controls. Requires the pinned adapter and Mathlib, built offline."""

import json
import subprocess
import sys
import unittest
from copy import deepcopy

from lath.backend import ALLOWED, COMMAND, ROOT, BackendError, LeanWorker, checked_result
from lath.verify import verify

SOURCE = """define twiceReal(x : ℝ) = 2 * x
theorem strict_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  calculation
    a ≤ b  by hab
      < c  by hbc
end
"""
NAMES = ["twiceReal", "strict_bound"]
PROLOGUE = "import Mathlib.Data.Real.Basic\n"
CLOSED = PROLOGUE + "theorem fresh : True := True.intro\n"


def _packet(number, code=CLOSED, **params):
    request = {
        "version": 2, "id": number, "method": "verify",
        "params": {"code": code, "names": ["fresh"], **params},
    }
    return json.dumps(request) + "\n"


# Simulate failures after a valid handshake. Every good payload comes from
# the real worker. These transport probes grant no proof credit of their own.
_PEER = """
import json, sys
handshake = json.loads(input())
print(json.dumps(dict(version=2, id=handshake["id"], result=INFO)))
request = json.loads(input())
frame = dict(version=2, id=request["id"], result=RESULT)
"""


def _peer(info, result, send):
    program = f"INFO = {info!r}\nRESULT = {result!r}\n" + _PEER + send
    return LeanWorker(command=(sys.executable, "-u", "-c", program))


class QualificationBackendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with LeanWorker() as worker:
            cls.info = worker.request("capabilities", {})
            cls.report = verify(SOURCE, backend=worker)
            cls.control = worker.request("verify", {"code": CLOSED, "names": ["fresh"]})

    def test_complete_live_evidence(self):
        self.assertTrue(self.report["verified"], self.report["lean"].get("message"))
        result = self.report["lean"]
        self.assertEqual([decl["name"] for decl in result["declarations"]], NAMES)
        self.assertEqual(result["auxiliaries"], ["twiceReal._proof_1"])
        self.assertEqual(result["auxiliaryEvidence"][0]["owner"], "twiceReal")
        self.assertEqual(set(result["expansions"]), {"twiceReal"})
        theorem = result["declarations"][1]
        self.assertEqual(theorem["kind"], "theorem")
        self.assertIn("propext", theorem["axioms"])
        self.assertIn("Trans.trans", theorem["dependencies"])
        for field, kind in (("typeExpr", "forall"), ("bodyExpr", "lambda")):
            graph = theorem[field]
            self.assertEqual(graph["nodes"][graph["root"]]["kind"], kind)
            self.assertTrue(theorem["instances"][field])
            for i in theorem["instances"][field]:
                node = graph["nodes"][i]
                self.assertEqual(node["kind"], "app")
                self.assertEqual(node["binderInfo"], "Lean.BinderInfo.instImplicit")
        for decl in result["declarations"] + result["auxiliaryEvidence"]:
            self.assertEqual(decl["imports"], ["Mathlib.Data.Real.Basic"])
            self.assertTrue(set(decl["axioms"]) <= ALLOWED)
            self.assertTrue(decl["bodyExpr"]["nodes"])

    def test_frame_faults_and_recovery(self):
        params = {"code": CLOSED, "names": ["fresh"]}
        for fault, expected in (
            ("print('{')", "transport"),
            ("print(json.dumps(frame), end='')", "invalid_frame"),
            ("print(json.dumps(frame)[:-1])", "transport"),
            ("print('{\"id\":0,' + json.dumps(frame)[1:])", "transport"),
            ("frame['result']['verified'] = True; print(json.dumps(frame))", "invalid_result"),
            ("frame['result']['status'] = float('nan'); print(json.dumps(frame))", "transport"),
            ("frame['result']['declarations'][0]['type'] = chr(0xd800); print(json.dumps(frame))",
             "invalid_result"),
            ("frame['id'] -= 1; print(json.dumps(frame))", "invalid_envelope"),
            ("frame['version'] = 1; print(json.dumps(frame))", "invalid_envelope"),
            ("frame['result']['declarations'].clear(); print(json.dumps(frame))", "invalid_result"),
            ("sys.exit(0)", "disconnected"),
        ):
            with self.subTest(fault=fault):
                with _peer(self.info, self.control, fault) as corrupt:
                    with self.assertRaises(BackendError) as error:
                        corrupt.request("verify", params)
                    self.assertEqual(error.exception.code, expected)
                    with self.assertRaises(BackendError) as late:
                        corrupt.request("verify", params)
                    self.assertEqual(late.exception.code, "closed")
                with _peer(self.info, self.control, "print(json.dumps(frame))") as replacement:
                    self.assertEqual(replacement.request("verify", params), self.control)

    def test_invalid_request_recovery(self):
        # Each negative request is followed by a reference to a declaration
        # from a previous frame (must fail) and a fresh valid reuse of its name.
        frames = [_packet(1)]
        faults = [
            ("{\n", "parse_error"),
            (_packet(2).replace('"id": 2', '"id": 2, "id": 2'), "parse_error"),
            (_packet(3).replace('"code":', r'"c\u006fde":"", "code":'), "parse_error"),
            (_packet(1), "stale_request"),
            (_packet(40, names=["fresh", "fresh"]), "invalid_params"),
            (_packet(50, budget=4097), "invalid_params"),
            (_packet(60, extra="unknown"), "invalid_params"),
            (_packet(70).replace('"version": 2', '"version": 1'), "unsupported_version"),
        ]
        # Keep well-formed IDs monotone except for the deliberate replay.
        for i, (bad, _) in enumerate(faults):
            frames += [
                bad,
                _packet(10 * i + 8, PROLOGUE + "theorem escaped : True := fresh\n", names=["escaped"]),
                _packet(10 * i + 9),
            ]
        ordered = PROLOGUE + "lemma x1 : True := True.intro\ntheorem x2 : True := x1\n"
        frames.append(_packet(80, ordered, names=["x2", "x1"]))
        frames.append(_packet(81, ordered, names=["x1", "x2"]))
        frames.append(_packet(90).rstrip("\n"))
        run = subprocess.run(
            COMMAND, cwd=ROOT, input="".join(frames), text=True, capture_output=True,
            timeout=120, check=True,
        )
        replies = [json.loads(line) for line in run.stdout.splitlines()]
        self.assertEqual(len(replies), len(frames))
        self.assertEqual(replies[0]["result"]["status"], "accepted")
        for i, (_, reason) in enumerate(faults):
            bad, escaped, good = replies[1 + i * 3 : 4 + i * 3]
            self.assertEqual(bad["error"]["code"], reason)
            self.assertEqual(escaped["result"]["status"], "rejected")
            self.assertEqual(good["id"], 10 * i + 9)
            self.assertEqual(good["result"]["status"], "accepted")
        self.assertEqual(replies[-3]["result"]["status"], "audit_failed")
        self.assertEqual(replies[-2]["result"]["status"], "accepted")
        self.assertEqual(replies[-1]["error"]["code"], "invalid_frame")
        # EOF terminates the old process. The class control used another
        # process and the same name, without sharing declarations.

    def test_partial_evidence_rejected(self):
        original = self.report["lean"]
        self.assertEqual(original["status"], "accepted")
        for group, index in (("declarations", 0), ("declarations", 1), ("auxiliaryEvidence", 0)):
            for field in original[group][index]:
                with self.subTest(group=group, index=index, field=field):
                    result = deepcopy(original)
                    del result[group][index][field]
                    self.assertEqual(
                        checked_result(result, NAMES, ["twiceReal"], ALLOWED)["status"],
                        "audit_failed",
                    )
        for field in original:
            with self.subTest(field=field):
                result = deepcopy(original)
                del result[field]
                self.assertEqual(
                    checked_result(result, NAMES, ["twiceReal"], ALLOWED)["status"],
                    "audit_failed",
                )
        for change in (
            lambda d: d.update(verified=True),
            lambda d: d["instances"]["typeExpr"].clear(),
            lambda d: d["instances"]["bodyExpr"].append(0),
            lambda d: d["dependencies"].pop(),
            lambda d: d["axioms"].pop(),
            lambda d: d["imports"].append("Lean"),
            lambda d: d["bodyExpr"].update(root=0),
            lambda d: d["bodyExpr"]["nodes"].append({"kind": "nat", "value": "1"}),
            lambda d: d["typeExpr"]["nodes"].__setitem__(0, {"kind": "bvar", "index": 99}),
            lambda d: d["typeExpr"]["nodes"].__setitem__(0, {"kind": "mvar", "id": "m"}),
        ):
            with self.subTest(mutation=change):
                result = deepcopy(original)
                change(result["declarations"][1])
                self.assertEqual(
                    checked_result(result, NAMES, ["twiceReal"], ALLOWED)["status"],
                    "audit_failed",
                )
