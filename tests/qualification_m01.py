"""M01 • Preserve the domain of a difference, negation and each written cast."""

from copy import deepcopy
import json
import unittest

from lath.backend import ALLOWED, LeanWorker, checked_result
from tests import qualification_explicit as explicit
from tests.formal_scalars import EXAMPLES, PREVIEW, command, proposition
from tests import qualification_h01 as choices
from tests.qualification_w01 import replay
from tools.spec_mir import validate


LATH = EXAMPLES / "Integers.lath"
LEAN = LATH.with_suffix(".lean")
CLAIMS = {
    "truncated": "2 - 5 = 0",
    "signed": "2 - 5 = -3",
    "negated": "-(2 - 5) = 3",
    "castFirst": "↑2 - 5 = -3",
    "castLast": "↑(2 - 5) = 0",
    "difference": "∀ (n : ℕ) (z : ℤ), -(↑n - z) < -(↑n - z) + 1",
}
# Heads of the actual instance arguments in the pinned Lean type graph.
INSTANCES = {
    "truncated": "instSubNat instHSub instOfNatNat instOfNatNat instOfNatNat",
    "signed": "Int.instSub instHSub instOfNat instOfNat Int.instNegInt instOfNat",
    "negated": "Int.instNegInt Int.instSub instHSub instOfNat instOfNat instOfNat",
    "castFirst": "Int.instSub instHSub instNatCastInt instOfNatNat instOfNat Int.instNegInt instOfNat",
    "castLast": "instNatCastInt instSubNat instHSub instOfNatNat instOfNatNat instOfNat",
    "difference": "Int.instLTInt Int.instNegInt Int.instSub instHSub instNatCastInt Int.instAdd instHAdd instOfNat",
}


def request(method, goal, context=""):
    source = f"lemma value\n{context}  show {goal}\nproof\n  by reflexivity\nend\n"
    return dict(version=2, method=method, params=dict(unit="Value.lath", source=source))


def instance_heads(declaration):
    nodes = declaration["typeExpr"]["nodes"]
    for index in declaration["instances"]["typeExpr"]:
        node = nodes[nodes[index]["argument"]]
        while node["kind"] == "app":
            node = nodes[node["function"]]
        yield node["name"]


class Integers(unittest.TestCase):
    def check_graph(self, report, source):
        graph = report["resolution"]["mir"]
        validate(graph, source, unit=report["unit"])
        self.assertEqual(graph["extensions"], {"integerScalars": 1})
        # Visit the statements, excluding a repeated term in a calculation link.
        nodes = {n["id"]: n for n in graph["nodes"]}
        operations = []

        def visit(key):
            node = nodes[key]
            for child in node["args"]:
                visit(child)
            if node["op"] in ("-", "↑ℤ", "neg"):
                operations.append(node["signature"])

        for edge in graph["edges"]:
            if edge["role"] == "conclusion" and nodes[edge["from"]]["kind"] == "declaration":
                visit(edge["to"])
        nat, sub = (["-", domain, domain, domain] for domain in ("ℕ", "ℤ"))
        neg, cast = ["neg", "ℤ", "ℤ"], ["↑ℤ", "ℕ", "ℤ"]
        self.assertEqual(operations, [nat, sub, neg, sub, neg, cast, sub, neg, nat, cast,
                                      cast, sub, neg, cast, sub, neg])

    def test_both_endpoints(self):
        reader = explicit.ExplicitTests()
        lean = replay(LEAN)
        expected = lean["original"]["evidence"]["result"]
        self.assertEqual(expected["status"], "accepted")
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(CLAIMS), [], ALLOWED)
        self.assertEqual([d["name"] for d in expected["declarations"]], list(CLAIMS))
        for d in expected["declarations"]:
            name = d["name"]
            self.assertEqual(d["type"], CLAIMS[name])
            self.assertEqual(d["axioms"], ["Quot.sound", "propext"] if name == "difference" else [])
            self.assertEqual(list(instance_heads(d)), INSTANCES[name].split())
            print(" ", name, proposition(d), d["type"], INSTANCES[name], flush=True)
        for path, result in [(LEAN, lean), (LATH, replay(LATH))]:
            self.assertEqual((result["status"], result["class"], result["verified"]),
                             ("converted", "natural", True))
            self.assertEqual(result["source"], path.read_text(encoding="utf-8"))
            self.assertFalse(result["dependsOnRetainedSource"])
            self.assertNotIn("by Lean", result["reconstructed"])
            self.assertEqual(result["fidelity"]["proofStructure"], "checked")
            imported = result["import"] if path == LATH else result["original"]
            self.assertEqual(imported["status"], "imported")
            reader.compare_result(expected, imported["evidence"]["result"])
            if path == LATH:
                reader.compare_report(result["original"], expected, result["source"], path.name)
                self.check_graph(result["original"], result["source"])
            reader.compare_report(result["replay"], expected, result["reconstructed"], path.name)
            self.check_graph(result["replay"], result["reconstructed"])
            print(" ", path.name, "six statements and proof bodies checked", flush=True)

        altered = deepcopy(expected["declarations"][1])
        altered["instances"]["typeExpr"].pop()
        with self.assertRaises(AssertionError):
            explicit.compare_declaration(self, expected["declarations"][1], altered)

    def test_rejected_domains(self):
        context = "  let n ∈ ℕ\n  let z ∈ ℤ\n"
        wrong = [
            ("(2 : ℕ) - 5 = 3", "", "proof.reflexivity"),
            ("(2 : ℤ) - 5 = 0", "", "proof.reflexivity"),
            ("(↑(2 : ℕ) : ℤ) - 5 = 0", "", "proof.reflexivity"),
            ("(↑((2 : ℕ) - 5) : ℤ) = -3", "", "proof.reflexivity"),
            ("2 - 5 = 0", "", "type.ambiguous"),
            ("n - z = z", context, "type.mismatch"),
            ("-n = z", context, "type.mismatch"),
            ("n = z", context, "type.mismatch"),
            ("(n : ℤ) = z", context, "type.mismatch"),
            ("(↑z : ℤ) = z", context, "type.mismatch"),
        ]
        replies = choices.ProofChoices().service(*(request("verify", g, c) for g, c, _ in wrong))
        for (goal, _, code), r in zip(wrong, replies, strict=True):
            self.assertEqual((r["exitCode"], r["result"]["verified"], r["result"]["state"]),
                             (1, False, "rejected"), goal)
            issues = [d for d in r["diagnostics"] if d["code"] == code]
            self.assertTrue(issues, (goal, r["diagnostics"]))
            if code == "proof.reflexivity":
                self.assertIn("ℤ" if "ℤ" in goal else "ℕ", issues[0]["message"])
            if goal == "n - z = z":
                self.assertTrue(any(d.get("actual") == ["ℕ", "ℤ"] for d in issues))
            print(" ", goal, code, flush=True)

    def test_kernel_controls(self):
        header = "import Mathlib.Data.Real.Basic\n\ntheorem value : "
        with LeanWorker(timeout=240) as worker:
            def check(goal):
                return worker.request("verify", dict(code=header + goal + " := rfl\n", names=["value"]))

            for goal in ["(2 : ℤ) - 5 = 0", "(2 : ℕ) - 5 = 3",
                         "(↑(2 : ℕ) : ℤ) - 5 = 0", "(↑((2 : ℕ) - 5) : ℤ) = -3"]:
                bad = check(goal)
                self.assertEqual(bad["status"], "rejected", goal)
                self.assertTrue(bad["diagnostics"])
                print(" ", goal, "rejected by Lean", flush=True)
            # The displayed type strings coincide. The typed propositions
            # and instance arguments must distinguish the two valid goals.
            rows = []
            for domain in ("ℕ", "ℤ"):
                good = check(f"(5 : {domain}) - 2 = 3")
                self.assertEqual(good["status"], "accepted")
                rows.append(good["declarations"][0])
            a, b = rows
            self.assertEqual(a["type"], b["type"])
            self.assertNotEqual(proposition(a), proposition(b))
            self.assertNotEqual(list(instance_heads(a)), list(instance_heads(b)))
            with self.assertRaises(AssertionError):
                explicit.compare_declaration(self, a, b)
            print("  5 - 2 = 3 has distinct propositions over ℕ and ℤ", flush=True)

    def test_paper(self):
        before = LATH.read_bytes()
        d = json.loads(command([PREVIEW, "doc", LATH, "--json"]), object_pairs_hook=explicit.unique)
        self.assertEqual(LATH.read_bytes(), before)
        self.assertEqual((d["exitCode"], d["diagnostics"], d["error"]), (0, [], None))
        self.assertIs(d["result"]["verified"], True)
        tex = d["result"]["tex"].encode()
        formulas = d["result"]["formulas"]
        self.assertEqual(len(formulas), 6)
        for row in formulas:
            self.assertEqual((row["role"], row["type"]), ("conclusion", "Prop"))
            self.assertEqual(tex[slice(*row["generated"])].decode(), row["tex"])
        self.assertEqual([row["tex"] for row in formulas[:5]], [
            r"(((2 : \mathbb{N}) - 5 : \mathbb{N}) = 0)",
            r"(((2 : \mathbb{Z}) - 5 : \mathbb{Z}) = (-3 : \mathbb{Z}))",
            r"((-((2 : \mathbb{Z}) - 5 : \mathbb{Z}) : \mathbb{Z}) = 3)",
            r"(((\uparrow (2 : \mathbb{N}) : \mathbb{Z}) - 5 : \mathbb{Z}) = (-3 : \mathbb{Z}))",
            r"((\uparrow ((2 : \mathbb{N}) - 5 : \mathbb{N}) : \mathbb{Z}) = 0)",
        ])
        self.assertEqual(formulas[-1]["tex"].count(r"(\uparrow n : \mathbb{Z}) - z : \mathbb{Z}"), 2)
        [inferred] = choices.ProofChoices().service(request("doc", "2 - 5 = -3"))
        self.assertIs(inferred["result"]["verified"], True)
        formula = inferred["result"]["formulas"][0]["tex"]
        self.assertEqual(formula, r"((2 - 5 : \mathbb{Z}) = (-3 : \mathbb{Z}))")
        print("  six mapped formulas and inferred domain", formula, flush=True)
