"""Check the bridge between explicit Core receipts and typed library declarations."""

from copy import deepcopy
from io import StringIO
import json
import unittest

from tests.formal_candidate import lean_error
from tests.formal_library import change_statement, check_generated, summarize
from tests.formal_proofs import read_proofs
from tests.formal_witnesses import fingerprint, value_hash, level
from tests.test_formal_proofs import choice
from tools.formal_declarations import checksum


class LibraryChecks(unittest.TestCase):
    def test_mutation_requires_an_error_at_the_candidate(self):
        reason = "Unknown constant `X.field`"
        plain = f"Wrong.lean:2:3: error: {reason}"
        typed = plain.replace("error:", "error(lean.unknownIdentifier):")
        self.assertTrue(lean_error(plain, reason))
        self.assertTrue(lean_error(typed, reason))
        warning = plain.replace("error:", "warning:")
        for text in (typed.replace("Wrong", "Other"), warning, "error: " + reason,
                     typed.replace(reason, "other") + "\n" + warning):
            self.assertFalse(lean_error(text, reason))

    def test_independent_receipt_and_bound_operand(self):
        data = choice()
        [term] = read_proofs(StringIO("Lath.proof " + json.dumps(data)), [data["name"]],
                             details=fingerprint)
        details = term["details"]
        self.assertEqual(details["dependencies"], ["True"])
        true = checksum(["constant", ["True"], []])
        fn = ["function", None, "Lean.BinderInfo.default", true]
        inner = checksum([*fn, checksum(["bound", 1])])
        self.assertEqual(details["value"], checksum([*fn, inner]))
        graph = data["bodyExpr"]
        graph["nodes"][2]["name"] = "renamed"
        self.assertEqual(details["value"], value_hash(graph))
        graph["nodes"][1]["index"] = 0
        self.assertNotEqual(details["value"], value_hash(graph))
        graph["nodes"][1]["index"] = 1
        graph["nodes"][2]["binderInfo"] = "Lean.BinderInfo.implicit"
        self.assertNotEqual(details["value"], value_hash(graph))

    def test_universe_order_and_unknown_node(self):
        self.assertEqual(level({"imax": [{"param": "u"}, {"succ": "zero"}]}),
                         ["imax", ["param", ["u"]], ["succ", 0]])
        with self.assertRaises(ValueError):
            level({"mvar": "u"})
        with self.assertRaises(ValueError):
            value_hash({"nodes": [{"kind": "axiom"}], "root": 0})

    def test_changed_statement_keeps_proof_and_siblings(self):
        src = 'module X\ntheorem h as "X.h"\n  show P\nproof\n  by P\nend\n'
        result = change_statement(src, "h", "P", "Q")
        self.assertEqual(result, src.replace("show P", "show Q"))
        with self.assertRaises(ValueError):
            change_statement(src + src, "h", "P", "Q")
        with self.assertRaises(ValueError):
            change_statement(src, "h", "by P", "by Q")

    def test_replaced_objects_and_imports(self):
        ref = {"modules": {"A": {"imports": ["Init", "Init", "B"]},
                           "B": {"imports": ["Init", "Init", "Mathlib"]}}}
        generated = {"A": {"imports": ["B"]}, "B": {"imports": ["Mathlib"]}}
        original = {"A": "a", "B": "b"}
        current = {"A": "a1", "B": "b1"}
        check_generated(generated, ref, original, current)
        for mutation, error in (({"A": "a1"}, "Missing object B"),
                                ({"A": "a1", "B": "b"}, "Stale original object B")):
            with self.assertRaisesRegex(ValueError, error):
                check_generated(generated, ref, original, mutation)
        for imports in ([], ["B", "Challenge"], ["B", "B"]):
            with self.assertRaisesRegex(ValueError, "Unexpected direct imports in A"):
                check_generated(dict(generated, A={"imports": imports}), ref, original, current)

    def test_no_loss_in_differential_archive(self):
        original = {"declarations": {"p": 1, "q": 2}}
        report = deepcopy(original)
        report["declarations"]["q"] = 3
        compact = summarize(original, report, {"p": "identical", "q": "separateProof"})
        self.assertEqual(compact["overrides"], {"q": 3})
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            summarize(original, {"declarations": {"q": 2}}, {})
