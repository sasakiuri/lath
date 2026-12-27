"""Check proof identity, scope and instance evidence on a tiny closed graph."""

from copy import deepcopy
import gzip
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tests.formal_candidate import manuscript_shape, round_trip
from tests.formal_proofs import read_proofs, summarize, support_record
from tools.formal_projects import OPENAI, digest


def choice():
    # Both arguments have the same type. The outer proof is selected.
    typ = dict(kind="const", name="True", levels=[])
    binder = dict(binderInfo="Lean.BinderInfo.default", domain=0)
    return {
        "name": "Example.pick", "statement": "True → True → True", "proof": "fun a b => a",
        "axioms": [], "levelParams": [], "typeInstances": [], "bodyInstances": [],
        "typeDependencies": ["True"], "proofDependencies": ["True"],
        "typeExpr": dict(root=2, nodes=[
            typ, dict(binder, kind="forall", name="a", body=0),
            dict(binder, kind="forall", name="b", body=1)]),
        "bodyExpr": dict(root=3, nodes=[
            typ, dict(kind="bvar", index=1), dict(binder, kind="lambda", name="b", body=1),
            dict(binder, kind="lambda", name="a", body=2)]),
        "binders": [dict(node=2, type="True"), dict(node=3, type="True")],
    }


class ProofEvidence(unittest.TestCase):
    def test_recovery_cannot_exchange_premises_or_branches(self):
        original = (Path(__file__).parent / "formal/Alternatives.lath").read_text()
        emission = dict(code="_root_.«Nat».«eq_zero_or_pos»", module="Examples.Alternatives",
                        imports=["Mathlib.Data.Real.Basic"], names=["Examples.impossible"])
        aliases, roles, _ = manuscript_shape(original)
        self.assertEqual(aliases, {"Nat.eq_zero_or_pos": "alternatives"})
        self.assertEqual(roles, ["assume"])
        reply = dict(state="pending", verified=False, diagnostics=[], emission=emission,
                     inputSHA256=digest(emission["code"].encode()))
        clean = json.dumps(dict(reply, source=original)).encode()
        with patch("tests.formal_candidate.subprocess.check_output", return_value=clean):
            self.assertEqual(round_trip(original, emission)["roles"], roles)
        for change in ("nonzero zero", "nonpositive zero"):
            altered = original.replace("nonpositive positive", change)
            data = json.dumps(dict(reply, source=altered)).encode()
            with patch("tests.formal_candidate.subprocess.check_output", return_value=data):
                with self.assertRaisesRegex(ValueError, "Changed manuscript structure"):
                    round_trip(original, emission)

    def test_unbound_reference_graph_cannot_supply_support(self):
        command = {"argv": ["lean", "LathAudit.lean"], "recordsSHA256": "0" * 64}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "LathAudit.jsonl.gz"
            path.write_bytes(gzip.compress(b"changed"))
            with self.assertRaisesRegex(ValueError, "Changed reference graph"):
                support_record(OPENAI, {"commands": [command]}, path, ("test",), {})

    def test_equal_types_do_not_hide_a_changed_proof(self):
        row = choice()
        original = summarize(row)
        self.assertEqual([x["directUses"] for x in original["binders"]], [[1], []])
        row["bodyExpr"]["nodes"][1]["index"] = 0
        changed = summarize(row)
        self.assertEqual(changed["type"], original["type"])
        self.assertNotEqual(changed["body"]["core"], original["body"]["core"])
        self.assertEqual([x["directUses"] for x in changed["binders"]], [[], [1]])

    def test_reject_bad_term_records(self):
        for error, alter in (
            ("Malformed body", lambda r: r["bodyExpr"]["nodes"][1].update(index=2)),
            ("Malformed body", lambda r: r["bodyInstances"].append(1)),
            ("Unapproved proof axiom", lambda r: r["axioms"].append("sorryAx")),
            ("Incomplete binder", lambda r: r["binders"].pop()),
            ("Incorrect body edges", lambda r: r["proofDependencies"].clear()),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                row = deepcopy(choice())
                alter(row)
                summarize(row)

    def test_order_is_part_of_the_inventory(self):
        row = choice()
        data = "Lath.proof " + json.dumps(row) + "\n"
        self.assertEqual(read_proofs(StringIO(data), [row["name"]]), [summarize(row)])
        with self.assertRaisesRegex(ValueError, "Wrong proof inventory"):
            read_proofs(StringIO(data + data), [row["name"]])
