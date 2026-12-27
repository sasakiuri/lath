"""W01 • Check the written occurrence, the proof operand and both conversion endpoints."""

import json
import unittest

from lath.backend import ALLOWED, LeanWorker, checked_result
from tests import qualification_explicit as explicit
from tests.formal_scalars import EXAMPLES, PREVIEW, PROBE, command, proposition
from tools.spec_mir import export


LATH = EXAMPLES / "DirectedEquality.lath"
LEAN = LATH.with_suffix(".lean")
CLAIMS = {
    "changeSecond": "∀ (x y : ℕ), x = y → x + x = x + y",
    "changeFirst": "∀ (x y : ℝ), x = y → x + x = y + x",
    "restoreSecond": "∀ (x y : ℝ), x = y → y + y = y + x",
    "restoreFirst": "∀ (x y : ℕ), x = y → y + y = x + y",
    "factorInside": "∀ (x y : ℝ), x = y → x * x + x = x * y + x",
    "twoLinks": "∀ (x y : ℕ), x = y → x = y → x * x = y * y",
}

# Declaration, step, proof, de Bruijn index at its use, direction,
# one-based occurrence, match count and zero-based operand path.
SITES = [
    ("changeSecond", 1, "h", 0, "forward", 2, 2, [1]),
    ("changeFirst", 1, "h", 0, "forward", 1, 2, [0]),
    ("restoreSecond", 1, "h", 0, "reverse", 2, 2, [1]),
    ("restoreFirst", 1, "h", 0, "reverse", 1, 2, [0]),
    ("factorInside", 1, "h", 0, "forward", 2, 3, [0, 1]),
    ("twoLinks", 1, "k", 0, "forward", 2, 2, [1]),
    ("twoLinks", 2, "h", 1, "forward", 1, 1, [0]),
]


def replay(path):
    response = json.loads(command([PREVIEW, "roundtrip", path, "--json"]),
                          object_pairs_hook=explicit.unique)
    if response["exitCode"] or response["diagnostics"] or response["error"]:
        raise AssertionError(response["diagnostics"])
    return response["result"]


def compile_sources(sources):
    requests = [dict(unit=LATH.name, source=s, budget=64) for s in sources]
    return json.loads(command([PROBE, "compile"], payload=json.dumps(requests).encode()),
                      object_pairs_hook=explicit.unique)


class DirectedEquality(unittest.TestCase):
    def check_sites(self, report, source):
        graph = report["resolution"]["mir"]
        self.assertTrue(graph == export(source, unit=report["unit"]))
        self.assertEqual(graph["extensions"], {"directedEquality": 1})
        nodes = {node["id"]: node for node in graph["nodes"]}
        edges = {(e["from"], e["role"], e["to"]) for e in graph["edges"]}
        sites = [o for o in report["resolution"]["obligations"] if "replacement" in o]
        for o, (claim, _, name, _, direction, n, count, path) in zip(sites, SITES, strict=True):
            site = o["replacement"]
            self.assertEqual((site["occurrence"], site["count"], site["path"]), (n, count, path))
            self.assertEqual(site["direction"], direction)
            self.assertIn(claim, o["step"])
            key = site["equality"]
            self.assertEqual(nodes[key]["name"], name)
            self.assertIn(key, o["context"])
            self.assertIn((o["reason"], "uses", site["use"]), edges)
            self.assertIn((site["use"], "refers", key), edges)
            eq = o["premises"][key]
            self.assertEqual(eq[:2], ["=", "Prop"])
            before, after = eq[2:] if direction == "forward" else reversed(eq[2:])
            self.assertEqual((site["from"], site["to"]), (before, after))
            domain = "ℕ" if "ℕ" in CLAIMS[claim] else "ℝ"
            self.assertEqual(site["domain"], domain)
            self.assertEqual(site["result"], o["goal"][3])
            left, right = o["goal"][2:]
            for side in path:
                self.assertEqual(left[:2], right[:2])
                self.assertIn(left[0], ("+", "*"))
                self.assertEqual(left[3 - side], right[3 - side])
                left, right = left[2 + side], right[2 + side]
            self.assertEqual((left, right), (before, after))
            self.assertEqual(nodes[site["expression"]]["ref"], before[2])
            start, end = site["span"]
            self.assertEqual(source.encode()[start:end].decode(), nodes[before[2]]["name"])

    def test_both_checked_endpoints(self):
        reader = explicit.ExplicitTests()
        lean = replay(LEAN)
        expected = lean["original"]["evidence"]["result"]
        self.assertEqual(expected["status"], "accepted")
        self.assertEqual([d["name"] for d in expected["declarations"]], list(CLAIMS))
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(CLAIMS), [], ALLOWED)
        for d in expected["declarations"]:
            self.assertEqual(d["type"], CLAIMS[d["name"]])
            self.assertEqual(d["axioms"], sorted(ALLOWED) if "ℝ" in d["type"] else [])
            self.assertEqual("Eq.symm" in d["dependencies"], d["name"].startswith("restore"))
            self.assertIn("congrArg", d["dependencies"])
            print(" ", d["name"], proposition(d), d["type"], flush=True)
        for r, path in ((lean, LEAN), (replay(LATH), LATH)):
            self.assertEqual((r["status"], r["class"], r["verified"]), ("converted", "natural", True))
            self.assertEqual(r["source"], path.read_text(encoding="utf-8"))
            self.assertFalse(r["dependsOnRetainedSource"])
            self.assertNotIn("by Lean", r["reconstructed"])
            self.assertEqual(r["fidelity"]["proofStructure"], "checked")
            imported = r["original"] if path == LEAN else r["import"]
            self.assertEqual(imported["status"], "imported")
            reader.compare_result(expected, imported["evidence"]["result"])
            if path == LATH:
                reader.compare_report(r["original"], expected, r["source"], path.name)
                self.check_sites(r["original"], r["source"])
            reader.compare_report(r["replay"], expected, r["reconstructed"], path.name)
            self.check_sites(r["replay"], r["reconstructed"])
            decisions = [d for d in r["reading"]["decisions"] if d["candidate"].startswith("substitution")]
            for row, (name, step, proof, index, direction, n, _, _) in zip(decisions, SITES, strict=True):
                # The Lean layout includes the initial calc line at index 0.
                layout_index = step if name == "twoLinks" else 0
                self.assertEqual((row["declaration"], row["step"]), (name, layout_index))
                self.assertTrue(row["path"] and not row["fallback"])
                [operand] = row["premises"]
                self.assertEqual((operand["sourceName"], operand["index"]), (proof, index))
                self.assertTrue(operand["path"].startswith(row["path"] + "."))
                self.assertEqual("in reverse" in row["candidate"], direction == "reverse")
                self.assertTrue(row["candidate"].endswith(f"occurrence {n}"))
            print(" ", path.name, "six complete proofs, seven selected occurrences", flush=True)

    def test_inspection(self):
        source = LATH.read_bytes()
        for claim, step, name, _, direction, n, count, path in SITES:
            raw = command([PREVIEW, "inspect", LATH, claim, f"s{step}", "--json"])
            response = json.loads(raw, object_pairs_hook=explicit.unique)
            view = response["result"]
            self.assertIs(view["verified"], False)
            row = view["replacement"]
            self.assertEqual(row["name"], name)
            self.assertEqual(row["premise"], "x = y")
            self.assertEqual(row["direction"], direction)
            self.assertEqual((row["occurrence"], row["count"], row["path"]), (n, count, path))
            self.assertEqual(source[slice(*row["nameSpan"])].decode(), name)
            self.assertEqual(source[slice(*row["span"])].decode(), row["selected"])
            self.assertEqual(row["selected"], "x" if direction == "forward" else "y")
            self.assertEqual(view["writtenGoal"], row["before"] + " = " + row["after"])
            self.assertEqual(view["requirements"][0]["replacement"]["equality"], row["equality"])
            print(" ", claim, step, name, row["span"], direction, row["before"], "→", row["after"])

    def test_lean_rejection_and_changed_operand(self):
        source = LEAN.read_text(encoding="utf-8")
        change, _ = source.split("theorem changeFirst")
        with LeanWorker(timeout=240) as worker:
            for old, new in [(".pos [2]", ".pos [1]"), ("[h]", "[← h]")]:
                self.assertEqual(change.count(old), 1)
                bad = worker.request("verify", dict(code=change.replace(old, new), names=["changeSecond"]))
                self.assertEqual(bad["status"], "rejected")
                self.assertTrue(bad["diagnostics"])
                print(" ", old, "→", new, "rejected by Lean")
            # Substituting h for k is type-correct, but changes the first proof operand.
            header = source.split("theorem changeSecond")[0]
            original = header + "theorem twoLinks" + source.split("theorem twoLinks")[1]
            self.assertEqual(original.count("[k]"), 1)
            terms = []
            for text in (original, original.replace("[k]", "[h]")):
                result = worker.request("verify", dict(code=text, names=["twoLinks"]))
                self.assertEqual(result["status"], "accepted")
                terms.append(result["declarations"][0])
            a, b = terms
            self.assertEqual(proposition(a), proposition(b))
            with self.assertRaises(AssertionError):
                explicit.compare_declaration(self, a, b)
            self.assertNotEqual(explicit.core(a["bodyExpr"], a["instances"]["bodyExpr"]),
                                explicit.core(b["bodyExpr"], b["instances"]["bodyExpr"]))
            print("  k → h accepted by Lean, rejected by ordered body comparison")

    def test_scope_and_selection(self):
        first, _ = LATH.read_text(encoding="utf-8").split("lemma changeFirst")
        cases = [
            (first.replace(" at occurrence 2", ""), "proof.replacement_ambiguous"),
            (first.replace("occurrence 2", "occurrence 1"), "proof.replacement_result"),
            (first.replace("occurrence 2", "occurrence 3"), "proof.replacement_occurrence"),
            (first.replace("x + y", "y + y"), "proof.replacement_result"),
            (first.replace("h : x = y", "h : x ≤ y"), "proof.replacement_equality"),
            (first.replace("show x", "show ∀ y : ℕ, x").replace("proof\n", "proof\n  take y\n"),
             "scope.capture"),
            (first.replace("  by substitution using h",
                           "  have q : x = y\n  proof\n    have k : x = y by h\n    by k\n  end\n"
                           "  by substitution using k"), "scope.unbound"),
        ]
        for report, (bad, error) in zip(compile_sources([s for s, _ in cases]), cases, strict=True):
            self.assertNotEqual(bad, first)
            self.assertFalse(report["verified"])
            self.assertEqual(report["state"], "rejected")
            self.assertIn(error, [i["code"] for i in report["diagnostics"]])
            self.assertIsNone(report.get("emission"))
            print(" ", error, repr(bad.split("proof\n", 1)[1].strip()))
