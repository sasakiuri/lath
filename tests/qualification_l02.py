"""L02 • Preserve the selected equality, including a named local copy."""

import json
import unittest

from lath.backend import ALLOWED, checked_result
from tests import qualification_explicit as explicit
from tests.formal_scalars import EXAMPLES, PREVIEW, command, proposition
from tests.qualification_l01 import facts, occurrence
from tests import qualification_readings as readings
from tests.qualification_w01 import compile_sources, replay
from tools.spec_mir import validate


LATH = EXAMPLES / "NamedPremises.lath"
LEAN = LATH.with_suffix(".lean")
# Source name, actual de Bruijn index, and the step introducing the fact
# when the proof operand is neither of the two original premises.
OPERANDS = {
    "firstChoice": ("h", 1, None, "symmetry"),
    "secondChoice": ("k", 0, None, "reversing equality k"),
    "localChoice": ("saved", 0, 0, "reversing equality saved"),
}
USES = [
    ("firstChoice", "rev", 0, 1, "exact"),
    ("secondChoice", "rev", 0, 1, "exact"),
    ("localChoice", "saved", 0, 1, "have"),
    ("localChoice", "rev", 1, 2, "exact"),
]


class NamedPremises(unittest.TestCase):
    def inspect_reading(self, report, imported):
        facts(self, report, imported, USES)
        rows = imported["evidence"]["result"]["declarations"]
        decisions = report["reading"]["decisions"]
        for row, (claim, (name, offset, step, reason)) in zip(rows, OPERANDS.items(), strict=True):
            self.assertEqual(row["name"], claim)
            [choice] = [d for d in decisions if d["declaration"] == claim
                        and d["original"].startswith("Lean Eq.symm ")]
            self.assertEqual(choice["original"], "Lean Eq.symm " + name)
            self.assertEqual((choice["candidate"], choice["class"], choice["fallback"]),
                             (reason, "natural", None))
            [operand] = choice["premises"] + choice["locals"]
            self.assertEqual(operand["sourceName"], name)
            self.assertEqual(operand["path"], choice["path"] + ".argument")
            self.assertEqual(operand.get("factStep"), step)
            graph = row["bodyExpr"]
            _, head, _ = occurrence(graph, choice["path"] + ".function" * 4)
            self.assertEqual((head["kind"], head["name"]), ("const", "Eq.symm"))
            i, arg, stack = occurrence(graph, operand["path"])
            self.assertEqual((arg["kind"], arg["index"], i), ("bvar", offset, operand["node"]))
            self.assertEqual(stack[-1 - offset], operand["binder"])
            self.assertEqual(graph["nodes"][operand["binder"]]["name"], name)
            print(" ", claim, reason, "index", offset, "at", operand["path"], flush=True)

    def test_both_endpoints(self):
        inputs = {path: path.read_bytes() for path in (LEAN, LATH)}
        reader = explicit.ExplicitTests()
        reply = json.loads(command([PREVIEW, "roundtrip", LEAN, "--json"]),
                           object_pairs_hook=explicit.unique)
        self.assertEqual((reply["exitCode"], reply["error"]), (0, None))
        # The two equalities are intentionally redundant. Exactly the
        # unchosen header premise of each theorem should be unused.
        for d, unused in zip(reply["diagnostics"], ("k", "h", "h"), strict=True):
            self.assertEqual((d["severity"], d["code"], d["file"]),
                             ("warning", "conversion.lean", LEAN.name))
            self.assertEqual(inputs[LEAN][slice(*d["span"])].decode(), unused)
            self.assertEqual(d["message"].splitlines()[0], f"unused variable `{unused}`")
        lean = reply["result"]
        expected = lean["original"]["evidence"]["result"]
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(OPERANDS), [], ALLOWED)
        for row in expected["declarations"]:
            self.assertEqual(row["type"], "∀ (a b : ℕ), a = b → a = b → b = a")
            self.assertEqual(row["axioms"], [])
            print(" ", row["name"], proposition(row), row["type"], flush=True)
        for path, report in [(LEAN, lean), (LATH, replay(LATH))]:
            self.assertEqual((report["verified"], report["class"], report["status"]),
                             (True, "natural", "converted"))
            self.assertFalse(report["dependsOnRetainedSource"])
            self.assertEqual(report["fidelity"]["proofStructure"], "checked")
            self.assertEqual(report["source"].encode(), inputs[path])
            imported = report["original" if path == LEAN else "import"]
            reader.compare_result(expected, imported["evidence"]["result"])
            self.inspect_reading(report, imported)
            endpoints = [(report["replay"], report["reconstructed"])]
            if path == LATH:
                endpoints.append((report["original"], report["source"]))
            for endpoint, source in endpoints:
                reader.compare_report(endpoint, expected, source, path.name)
                validate(endpoint["resolution"]["mir"], source, unit=endpoint["unit"])
                reasons = [(s.split()[1], s.split(" by ", 1)[1]) for s in source.splitlines()
                           if s.strip().startswith("have ")]
                self.assertEqual(reasons, [
                    ("rev", "symmetry"), ("rev", "reversing equality k"),
                    ("saved", "k"), ("rev", "reversing equality saved"),
                ])
        self.assertEqual({path: path.read_bytes() for path in inputs}, inputs)

    def test_swapped_operands(self):
        readings.ReadingsTests().check_group(["compare_named_choice"], [
            f"named {case} mismatch bodyExpr" for case in ("first", "second", "named", "local")
        ])

    def test_selective_fallback(self):
        readings.ReadingsTests().check_group(["selective_fallback"], ["proposal selective structured"])

    def test_reject_invalid_operands(self):
        positive = LATH.read_text().split("theorem localChoice")[0]
        cases = [
            ("reversing equality k", "reversing equality absent", "scope.unbound"),
            ("reversing equality k", "reversing equality rev", "scope.unbound"),
            ("assume k : a = b", "assume k : b = a", "proof.scalar"),
            ("assume k : a = b", "assume k : a ≤ b", "proof.scalar"),
        ]
        sources = [positive.replace(before, after) for before, after, _ in cases]
        for report, (before, after, code) in zip(compile_sources(sources), cases, strict=True):
            self.assertEqual((report["state"], report["verified"]), ("rejected", False))
            self.assertIsNone(report.get("emission"))
            self.assertIn(code, [d["code"] for d in report["diagnostics"]])
            print(" ", before, "→", after, code)
