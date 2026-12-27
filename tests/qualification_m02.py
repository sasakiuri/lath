"""M02 • Rational literals, typed proof operands and nonzero obligations."""

from fractions import Fraction
import json
import unittest

from lath.backend import ALLOWED, LeanWorker, checked_result
from tests import qualification_explicit as explicit
from tests import qualification_h01 as choices
from tests.formal_scalars import EXAMPLES, PREVIEW, command, proposition
from tests.qualification_m01 import instance_heads
from tests.qualification_w01 import replay
from tools.spec_mir import validate


LATH = EXAMPLES / "Rationals.lath"
LEAN = LATH.with_suffix(".lean")
CLAIMS = {
    "thirdAndSixth": "1 / 3 + 1 / 6 = 1 / 2",
    "reduceFraction": "2 / 4 = 1 / 2",
    "negativeDenominator": "3 / -6 = -1 / 2",
    "shiftInteger": "∀ (z : ℤ), ↑z < ↑z + 1",
    "cancel": "∀ (x : ℚ), x ≠ 0 → x / x = 1",
}
INSTANCES = {
    "thirdAndSixth": "Rat.instAdd instHAdd Rat.instDiv instHDiv " + "Rat.instOfNat " * 4,
    "reduceFraction": "Rat.instDiv instHDiv " + "Rat.instOfNat " * 3,
    "negativeDenominator": "Rat.instDiv instHDiv Rat.instOfNat Rat.instNeg " + "Rat.instOfNat " * 3,
    "shiftInteger": "Rat.instLT Rat.instIntCast Rat.instAdd instHAdd Rat.instOfNat",
    "cancel": "Rat.instOfNat Rat.instDiv instHDiv Rat.instOfNat",
}


def request(goal, reason, context=""):
    source = f"lemma value\n{context}  show {goal}\nproof\n  by {reason}\nend\n"
    return dict(version=2, method="verify", params=dict(unit="Value.lath", source=source))


class Rationals(unittest.TestCase):
    def check_graph(self, report, source):
        graph = report["resolution"]["mir"]
        validate(graph, source, unit=report["unit"])
        self.assertEqual(graph["extensions"], dict(integerScalars=1, rationalScalars=1))
        nodes = graph["nodes"]
        quotients = [n for n in nodes if n.get("op") == "/"]
        self.assertEqual(len(quotients), 8)
        for row in quotients:
            self.assertEqual(row["signature"], ["/", "ℚ", "ℚ", "ℚ"])
        self.assertNotIn("fraction", quotients[-1])
        written = [(1, 3), (1, 6), (1, 2), (2, 4), (1, 2), (3, -6), (-1, 2)]
        for row, (n, d) in zip(quotients[:-1], written, strict=True):
            q = Fraction(n, d)
            self.assertEqual(row["fraction"], dict(written=[str(n), str(d)],
                                                   value=[str(q.numerator), str(q.denominator)]))
        self.assertEqual([n["signature"] for n in nodes if n.get("op") in ("↑ℚ", "≠")],
                         [["↑ℚ", "ℤ", "ℚ"]] * 2 + [["≠", "ℚ", "ℚ", "Prop"]])

    def test_both_endpoints(self):
        reader = explicit.ExplicitTests()
        saved = {p: p.read_bytes() for p in (LATH, LEAN)}
        lean = replay(LEAN)
        expected = lean["original"]["evidence"]["result"]
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(CLAIMS), [], ALLOWED)
        self.assertEqual([d["name"] for d in expected["declarations"]], list(CLAIMS))
        for row in expected["declarations"]:
            name = row["name"]
            self.assertEqual(row["type"], CLAIMS[name])
            self.assertEqual(row["axioms"], sorted(ALLOWED))
            self.assertEqual(list(instance_heads(row)), INSTANCES[name].split())
            print(" ", name, proposition(row), row["type"], *instance_heads(row), flush=True)
        for path, result in [(LEAN, lean), (LATH, replay(LATH))]:
            self.assertEqual((result["status"], result["class"], result["verified"]),
                             ("converted", "natural", True))
            self.assertFalse(result["dependsOnRetainedSource"])
            self.assertNotIn("by Lean", result["reconstructed"])
            self.assertEqual(result["fidelity"]["proofStructure"], "checked")
            self.assertEqual(result["source"].encode(), saved[path])
            decisions = result["reading"]["decisions"]
            self.assertEqual([d["candidate"] for d in decisions],
                             ["common denominators", "cross multiplication", "cross multiplication",
                              "adding one", "cancellation h"])
            [operand] = decisions[-1]["premises"]
            self.assertEqual((operand["sourceName"], operand["index"]), ("h", 0))
            imported = result["import"] if path == LATH else result["original"]
            self.assertEqual(imported["status"], "imported")
            reader.compare_result(expected, imported["evidence"]["result"])
            if path == LATH:
                reader.compare_report(result["original"], expected, result["source"], path.name)
                self.check_graph(result["original"], result["source"])
            reader.compare_report(result["replay"], expected, result["reconstructed"], path.name)
            self.check_graph(result["replay"], result["reconstructed"])
            print(" ", path.name, "five typed proofs, seven fractions, div_self h", flush=True)
        self.assertEqual({p: p.read_bytes() for p in saved}, saved)

    def test_kernel_controls(self):
        with LeanWorker(timeout=240) as worker:
            def check(declaration):
                code = "import Mathlib.Data.Real.Basic\n\ntheorem value " + declaration + "\n"
                return worker.request("verify", dict(code=code, names=["value"]))

            # Lean has total division. Rejecting a written 1/0 is a source rule.
            self.assertEqual(check(": (1 : ℚ) / 0 = 0 := div_zero _")["status"], "accepted")
            for statement in ("(x : ℚ) : x / x = 1 := div_self",
                              "(x y : ℚ) (h : y ≠ 0) : x / x = 1 := div_self h",
                              "(x : ℚ) (h : 0 ≠ x) : x / x = 1 := div_self h"):
                bad = check(statement)
                self.assertEqual(bad["status"], "rejected")
                self.assertTrue(bad["diagnostics"])
                print("  Lean rejected", statement, flush=True)
            proofs = []
            for label in ("h", "k"):
                reply = check("(x : ℚ) (h k : x ≠ 0) : x / x = 1 := div_self " + label)
                self.assertEqual(reply["status"], "accepted")
                proofs.append(reply["declarations"][0])
            self.assertEqual(proposition(proofs[0]), proposition(proofs[1]))
            with self.assertRaises(AssertionError):
                explicit.compare_declaration(self, *proofs)
            print("  distinct div_self operands at one accepted proposition", flush=True)

    def test_open_and_rejected(self):
        reason = "proof.reason_type_mismatch"
        variables = "  let x, y ∈ ℚ\n"
        limit = 2**127 - 1
        bad = [
            ("(1 : ℚ) / 0 = 0", "reflexivity", "", "fraction.zero_denominator"),
            ("(3 : ℚ) / (-0) = 0", "cross multiplication", "", "fraction.zero_denominator"),
            (f"({limit + 1} : ℚ) / 1 = 0", "cross multiplication", "", "fraction.range"),
            ("(9007199254740993 : ℚ) / 9007199254740992 = 1 / 1", "cross multiplication", "", reason),
            ("(1 : ℚ) / 3 + 1 / 7 = 1 / 2", "common denominators", "", reason),
            ("(3 : ℚ) / 6 = -1 / 2", "cross multiplication", "", reason),
            ("(↑n : ℚ) = 1", "reflexivity", "  let n ∈ ℕ\n", "type.mismatch"),
            ("x / x = 1", "cancellation h", variables + "  assume h : y ≠ 0\n", reason),
            ("x / x = 1", "cancellation h", variables + "  assume h : 0 ≠ x\n", reason),
            ("x / y = 1", "cancellation h", variables + "  assume h : y ≠ 0\n", reason),
        ]
        requests = [request(g, r, c) for g, r, c, _ in bad]
        requests += [request("x / x = 1", "cancellation", variables),
                     request(f"({limit} : ℚ) / 1 + 1 / 1 = 1 / 1", "common denominators"),
                     request("x / 0 = x / 0", "reflexivity", variables)]
        *replies, missing, overflow, total = choices.ProofChoices().service(*requests)
        for (goal, _, _, code), r in zip(bad, replies, strict=True):
            self.assertEqual((r["exitCode"], r["result"]["verified"], r["result"]["state"]),
                             (1, False, "rejected"), goal)
            self.assertIn(code, [d["code"] for d in r["diagnostics"]], goal)
            print(" ", goal, code, flush=True)
        for r, code in [(missing, "proof.nonzero_required"), (overflow, "scope.limit")]:
            result = r["result"]
            self.assertEqual((r["exitCode"], result["state"], result["verified"]),
                             (1, "incomplete", False))
            self.assertIsNone(result["emission"])
            self.assertEqual([d["code"] for d in r["diagnostics"]], [code])
        resolution = missing["result"]["resolution"]
        [obligation] = resolution["obligations"]
        [x] = [n for n in resolution["mir"]["nodes"] if n["kind"] == "binder" and n["name"] == "x"]
        required = ["≠", "Prop", ["reference", "ℚ", x["id"]], ["number", "ℚ", "0"]]
        self.assertEqual(obligation["required"], required)
        self.assertEqual(missing["diagnostics"][0]["expected"], required)
        self.assertEqual((total["exitCode"], total["result"]["verified"]), (0, True))
        print("  missing premise", required, "and open arithmetic limit", flush=True)

    def test_paper(self):
        source = LATH.read_bytes()
        reply = json.loads(command([PREVIEW, "doc", LATH, "--json"]), object_pairs_hook=explicit.unique)
        self.assertEqual(LATH.read_bytes(), source)
        self.assertEqual((reply["exitCode"], reply["diagnostics"], reply["error"]), (0, [], None))
        self.assertIs(reply["result"]["verified"], True)
        tex = reply["result"]["tex"].encode()
        formulas = reply["result"]["formulas"]
        statements = ["(1 : ℚ) / 3 + 1 / 6 = 1 / 2", "(2 : ℚ) / 4 = 1 / 2", "(3 : ℚ) / (-6) = -1 / 2",
                      "(↑z : ℚ) < (↑z : ℚ) + 1", "x ≠ 0", "x / x = 1"]
        for row, statement in zip(formulas, statements, strict=True):
            self.assertEqual(row["type"], "Prop")
            self.assertEqual(source[slice(*row["source"])].decode(), statement)
            self.assertEqual(tex[slice(*row["generated"])].decode(), row["tex"])
        self.assertEqual([row["tex"] for row in formulas], [
            r"(((\frac{(1 : \mathbb{Q})}{3} : \mathbb{Q}) + (\frac{1}{6} : \mathbb{Q}))"
            r" = (\frac{1}{2} : \mathbb{Q}))",
            r"((\frac{(2 : \mathbb{Q})}{4} : \mathbb{Q}) = (\frac{1}{2} : \mathbb{Q}))",
            r"((\frac{(3 : \mathbb{Q})}{(-6 : \mathbb{Q})} : \mathbb{Q})"
            r" = (\frac{(-1 : \mathbb{Q})}{2} : \mathbb{Q}))",
            r"((\uparrow z : \mathbb{Q}) < ((\uparrow z : \mathbb{Q}) + 1))",
            r"(x \ne 0)", r"((\frac{x}{x} : \mathbb{Q}) = 1)",
        ])
        print("  six mapped formulas preserve written fractions, cast and premise", flush=True)
