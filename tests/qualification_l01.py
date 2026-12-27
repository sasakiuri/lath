"""L01 • Check typed local facts at the written and elaborated proof sites."""

import unittest

from lath.backend import ALLOWED, checked_result
from tests import qualification_explicit as explicit
from tests import qualification_h01 as choices
from tests.formal_scalars import EXAMPLES, proposition
from tests.qualification_w01 import replay
from tools.spec_mir import validate


LATH = EXAMPLES / "LocalFacts.lath"
LEAN = LATH.with_suffix(".lean")
CLAIMS = {
    "reverseOnce": "∀ (a b : ℕ), a = b → b = a",
    "withCalculation": "∀ (a b c : ℕ), a = b → a = c → b = c",
    "reverseChain": "∀ (a b c : ℕ), a = b → b = c → c = a",
}
BRANCHES = """import Mathlib.Data.Real.Basic

theorem branches (P : Prop) (h : P ∨ P) : P := by
  apply Or.elim h
  · intro p
    have saved : P := p
    exact saved
  · intro q
    have saved : P := q
    exact saved
"""


def request(source):
    return dict(version=2, method="roundtrip", params=dict(unit="LocalFacts.lean", lean=True, source=source))


def occurrence(graph, path):
    """Independently follow one full occurrence path and its lexical scope."""
    root, *edges = path.split(".")
    if root != "bodyExpr":
        raise ValueError(path)
    stack = []
    i = graph["root"]
    for edge in edges:
        node = graph["nodes"][i]
        if edge == "body" and node["kind"] in ("lambda", "forall", "let"):
            stack.append(i)
        i = node[edge]
    return i, graph["nodes"][i], stack


def facts(test, endpoint, imported, expected):
    decisions = endpoint["reading"]["decisions"]
    result = imported["evidence"]["result"]
    observed = []
    for src, declaration, summary in zip(imported["declarations"], result["declarations"],
                                         endpoint["reading"]["declarations"], strict=True):
        name = src["name"]
        test.assertEqual((declaration["name"], summary["name"]), (name, name))
        graph = declaration["bodyExpr"]
        steps = src["provenance"]
        for s in steps:
            test.assertEqual(imported["source"].encode()[slice(*s["span"])].decode(), s["source"])
        bindings = {b["fact"]["step"]: b for b in summary["bindings"] if "fact" in b}
        test.assertEqual(set(bindings), {i for i, s in enumerate(steps) if s["kind"] in ("have", "subproof")})
        for i, b in bindings.items():
            fact = b["fact"]
            test.assertEqual(fact["span"], steps[i]["span"])
            node, binder, _ = occurrence(graph, b["path"])
            test.assertEqual((node, binder["kind"], binder["name"]), (b["node"], "lambda", b["sourceName"]))
            parent = b["path"].removesuffix(".argument")
            test.assertEqual(fact["valuePath"], parent + ".function.argument")
            _, head, _ = occurrence(graph, parent + ".function" * 4)
            test.assertEqual(head["name"], "letFun")
        for d in (d for d in decisions if d["declaration"] == name):
            test.assertEqual(d["span"], steps[d["step"]]["span"])
            if d["form"] == "have":
                test.assertEqual(d["path"], bindings[d["step"]]["fact"]["valuePath"])
            for use in d["locals"]:
                if "factStep" not in use:
                    continue
                step = use["factStep"]
                b = bindings[step]
                test.assertLess(step, d["step"])
                test.assertTrue(use["path"].startswith(b["path"] + ".body"))
                node, var, stack = occurrence(graph, use["path"])
                test.assertEqual((node, var["kind"], var["index"]), (use["node"], "bvar", use["index"]))
                test.assertEqual(stack[-1 - var["index"]], b["node"])
                test.assertEqual((use["binder"], use["sourceName"]), (b["node"], b["sourceName"]))
                observed.append((name, b["sourceName"], step, d["step"], d["form"]))
    test.assertEqual(observed, expected)
    print("  checked local uses", observed, flush=True)


class LocalFacts(unittest.TestCase):
    def check_lath(self, report, source):
        graph = report["resolution"]["mir"]
        validate(graph, source, unit=report["unit"])
        spans = {n["id"]: n["span"] for n in graph["syntax"]}
        local = [n for n in graph["nodes"] if n.get("role") == "fact" and n["kind"] == "binder"]
        self.assertEqual([n["name"] for n in local], ["rev", "rev", "across", "rev"])
        for b in local:
            self.assertEqual(source.encode()[slice(*spans[b["origin"]])].decode(), b["name"])
        self.assertEqual(len({n["id"] for n in local}), 4)
        # The first two local references have the same spelling but different
        # declarations. Follow the source graph instead of choosing by name.
        for b in local:
            if b["name"] == "rev":
                [edge] = [e for e in graph["edges"] if e["role"] == "refers" and e["to"] == b["id"]]
                [use] = [n for n in graph["nodes"] if n["id"] == edge["from"]]
                self.assertEqual(use["name"], "rev")
                self.assertEqual(source.encode()[slice(*spans[use["origin"]])].decode(), "rev")
                self.assertLess(spans[b["origin"]][1], spans[use["origin"]][0])

    def test_exact_calc_and_nested_proof(self):
        reader = explicit.ExplicitTests()
        inputs = {p: p.read_bytes() for p in (LATH, LEAN)}
        lean = replay(LEAN)
        expected = lean["original"]["evidence"]["result"]
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(CLAIMS), [], ALLOWED)
        self.assertEqual([d["name"] for d in expected["declarations"]], list(CLAIMS))
        for row in expected["declarations"]:
            self.assertEqual(row["type"], CLAIMS[row["name"]])
            self.assertEqual(row["axioms"], [])
            print(" ", row["name"], proposition(row), row["type"], flush=True)
        for p, r in [(LEAN, lean), (LATH, replay(LATH))]:
            self.assertEqual((r["status"], r["verified"]), ("converted", True))
            self.assertFalse(r["dependsOnRetainedSource"])
            self.assertEqual(r["fidelity"]["proofStructure"], "checked")
            self.assertEqual(r["source"].encode(), inputs[p])
            imported = r["import"] if p == LATH else r["original"]
            reader.compare_result(expected, imported["evidence"]["result"])
            if p == LATH:
                reader.compare_report(r["original"], expected, r["source"], p.name)
                self.check_lath(r["original"], r["source"])
            reader.compare_report(r["replay"], expected, r["reconstructed"], p.name)
            self.check_lath(r["replay"], r["reconstructed"])
            facts(self, r, imported, [
                ("reverseOnce", "rev", 0, 1, "exact"),
                ("withCalculation", "rev", 0, 2, "link"),
                ("reverseChain", "across", 0, 4, "have"),
                ("reverseChain", "rev", 4, 5, "exact"),
            ])
        self.assertEqual({p: p.read_bytes() for p in inputs}, inputs)

    def test_sibling_scopes(self):
        [reply] = choices.ProofChoices().service(request(BRANCHES))
        result = reply["result"]
        self.assertTrue(result["verified"], result["diagnostics"])
        facts(self, result, result["original"], [
            ("branches", "saved", 2, 3, "exact"),
            ("branches", "saved", 5, 6, "exact"),
        ])

    def test_unsupported_before_submission(self):
        original = LEAN.read_text(encoding="utf-8")
        cases = [
            (original.replace(":= Eq.symm h", ":= Eq.symm rev", 1), "rev"),
            (original.replace("exact rev", "exact missing", 1), "missing"),
            (original.replace(":= Eq.symm h", ":= by simp", 1), "simp"),
            (original.replace("rev : b = a", "rev", 1), ":="),
            (original.replace("exact rev", "exact rev\n  skip", 1), "skip"),
            (BRANCHES.replace("    have saved : P := q\n", ""), "saved"),
            (original.replace("have rev : c = a := Eq.symm across", "have rev : c = a := by\n    exact h"),
             "exact"),
        ]
        bad = original.replace(":= Eq.symm h", ":= h", 1)
        *replies, rejected = choices.ProofChoices().service(
            *(request(s) for s, _ in cases), request(bad))
        for (source, token), reply in zip(cases, replies, strict=True):
            r = reply["result"]
            self.assertEqual((reply["exitCode"], r["status"], r["verified"]), (1, "unsupported", False))
            entry = r["original"]
            self.assertEqual((entry["submitted"], entry["evidence"], entry["declarations"]), (False, None, []))
            self.assertEqual((entry["source"], entry["revision"]), (source, choices.digest(source)))
            [issue] = entry["diagnostics"]
            self.assertEqual(issue["code"], "conversion.unsupported")
            self.assertEqual(source.encode()[slice(*issue["span"])].decode(), token)
            print("  stopped before submission", issue["span"], token, flush=True)
        r = rejected["result"]
        self.assertEqual((r["status"], r["verified"]), ("rejected", False))
        self.assertIs(r["original"]["submitted"], True)
        [issue] = r["original"]["diagnostics"]
        self.assertEqual(issue["code"], "conversion.lean")
        self.assertEqual(bad.encode()[slice(*issue["span"])], b"h")
        self.assertIn("type mismatch", issue["message"])
        print("  wrong direction rejected at", issue["span"], flush=True)
