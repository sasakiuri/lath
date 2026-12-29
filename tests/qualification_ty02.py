"""TY02 • Function extensionality, fresh inputs and the resulting axiom audit."""

import subprocess
import unittest

from tests.formal_audit import explicit_tree
from tests.formal_functions import (check_composition, composition_artifacts, inspect,
                                    preview, recover)
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT


EXAMPLE = ROOT / "docs/milestones/Pointwise.lath"
COUNTEREXAMPLE = ROOT / "tests/formal/OnePoint.lean"
COMPOSE = "Examples.compose"
IDENTITY = "Examples.composeIdentity"
INSTANCES = {"Examples.onNaturals": "Nat.succ", "Examples.onBooleans": "Bool.not"}
EXPECTED = {COMPOSE: "definition", IDENTITY: "theorem", **dict.fromkeys(INSTANCES, "theorem")}


def checked(code):
    return inspect(code, EXPECTED, composition_artifacts(COMPOSE))


class Pointwise(unittest.TestCase):
    def setUp(self):
        self.source = EXAMPLE.read_text(encoding="utf-8")
        self.reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")

    def test_arbitrary_input(self):
        rows = checked(self.reference)
        check_composition(rows[COMPOSE])
        generic = rows[IDENTITY]
        self.assertEqual(generic["levelParams"], ["u", "v"])
        self.assertEqual(generic["typeDependencies"], ["Eq", COMPOSE, "id"])
        self.assertEqual(generic["proofDependencies"], ["Eq.refl", COMPOSE, "funext", "id"])
        for key, kind, tree in [
            ("typeExpr", "forall", ["Eq", [COMPOSE, ["id"], 0], 0]),
            ("bodyExpr", "lambda", ["funext", ["lambda", 2, ["Eq.refl", [1, 0]]]]),
        ]:
            graph = generic[key]
            index = graph["root"]
            for mode in ("implicit", "implicit", "default"):
                binder = graph["nodes"][index]
                self.assertEqual((binder["kind"], binder["binderInfo"]),
                                 (kind, "Lean.BinderInfo." + mode))
                index = binder["body"]
            self.assertEqual(explicit_tree(dict(graph, root=index)), tree)
            print("  applied operands", key, tree)
        for name, function in INSTANCES.items():
            row = rows[name]
            self.assertEqual(explicit_tree(row["typeExpr"]), ["Eq", [COMPOSE, ["id"], function], function])
            self.assertEqual(explicit_tree(row["bodyExpr"]), [IDENTITY, function])
            self.assertEqual(row["proofDependencies"], sorted([IDENTITY, function.split(".")[0], function]))
        for name in (IDENTITY, *INSTANCES):
            self.assertEqual(rows[name]["axioms"], ["Quot.sound"])
        initial = preview(self.source)
        self.assertEqual(initial["emission"]["names"], list(EXPECTED))
        for endpoint in (initial, recover(initial["emission"])):
            observed = checked(endpoint["emission"]["code"])
            for name in EXPECTED:
                self.assertEqual(summarize(observed[name]), summarize(rows[name]))

    def test_fresh_scope(self):
        initial = preview(self.source)
        recovered = recover(initial["emission"])
        for result, source in [(initial, self.source), (recovered, recovered["source"])]:
            mir = result["mir"]
            self.assertEqual(mir["extensions"]["pointwise"], 1)
            [entry] = mir["pointwise"]
            nodes = {n["id"]: n for n in mir["nodes"]}
            ranges = {n["id"]: n["span"] for n in mir["syntax"]}
            binder = nodes[entry["binder"]]
            step = nodes[entry["step"]]
            owner = nodes[entry["owner"]]
            self.assertEqual((owner["name"], step["form"], binder["role"]), (IDENTITY, "pointwise", "pointwise"))
            self.assertEqual((entry["principle"], entry["input"], binder["name"]), ("funext", "x", "x"))
            edges = [(e["from"], e["role"], e["to"]) for e in mir["edges"]]
            self.assertIn((owner["id"], "step", step["id"]), edges)
            self.assertIn((step["id"], "binds", binder["id"]), edges)
            [use] = [nodes[n] for n, role, to in edges if role == "refers" and to == binder["id"]]
            start, end = entry["scope"]
            lo, hi = ranges[use["origin"]]
            data = source.encode()
            self.assertEqual(start, ranges[step["origin"]][1])
            self.assertEqual(end, data.index(b"\nend", start) + 1)
            self.assertTrue(start <= lo < hi <= end)
            self.assertEqual(data[lo:hi], b"x")
            print("  arbitrary input", entry, "use", [lo, hi])
        for old, new, code in [
            ("pointwise x", "pointwise f", "scope.duplicate"),
            ("pointwise x", "pointwise y", "scope.unknown"),
            ("by composeIdentity(negate)", "by reflexive(x)", "scope.unknown"),
        ]:
            [issue] = preview(self.source.replace(old, new), accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], code)
            print("  rejected", new, code, issue["span"])

    def test_one_chosen_input(self):
        fixed = self.source.replace("let f : A → B\n  show", "let f : A → B\n  let x : A\n  show")
        emission = preview(fixed.replace("  pointwise x\n", ""))["emission"]
        for out in (emission, recover(emission)["emission"]):
            check = subprocess.run(["lean", "--stdin"], input=out["code"], text=True,
                                   capture_output=True, timeout=120)
            self.assertEqual(check.returncode, 1)
            self.assertIn("error: type mismatch\n  Eq.refl (f x)", check.stdout)
            self.assertIn("f x = f x : Prop\nbut is expected to have type\n  compose id f = f", check.stdout)
            print("  chosen input rejected", *check.stdout.splitlines()[:6])
        # This independent counterexample is necessary since this particular
        # composition is also definitionally equal to the map.
        subprocess.run(["lean", "-DwarningAsError=true", COUNTEREXAMPLE], check=True, timeout=120)
        print("  zero and identity agree at zero but disagree at one")

    def test_same_statement_different_evidence(self):
        other = self.reference.replace("funext (fun x => Eq.refl (f x))", "Eq.refl f")
        baseline = checked(self.reference)
        alternative = checked(other)
        for name in (IDENTITY, *INSTANCES):
            self.assertEqual(summarize(baseline[name])["type"], summarize(alternative[name])["type"])
            self.assertEqual(baseline[name]["axioms"], ["Quot.sound"])
            self.assertEqual(alternative[name]["axioms"], [])
        self.assertNotEqual(summarize(baseline[IDENTITY])["body"], summarize(alternative[IDENTITY])["body"])
        self.assertNotIn("funext", alternative[IDENTITY]["proofDependencies"])
        print("  definitional equality alone would drop the requested extensionality proof")
