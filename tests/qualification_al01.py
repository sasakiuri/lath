"""AL01 • Named laws, explicit structure selection and generic carriers."""

import json
import subprocess
import unittest

from tests.formal_audit import encode
from tests.formal_functions import inspect, mathlib_environment
from tests.formal_operations import applied, preview, recover, selection
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT
from tests.formal_scalars import PREVIEW, command


EXAMPLE = ROOT / "docs/milestones/Operations.lath"
CLAIMS = ("associate", "exchange", "identities", "inherited", "selectFirst", "selectSecond")
EXPECTED = dict.fromkeys(("Examples." + name for name in CLAIMS), "theorem")


class Operations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = mathlib_environment()
        cls.source = EXAMPLE.read_text(encoding="utf-8")
        cls.reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")

    def test_chosen_operations(self):
        original = inspect(self.reference, EXPECTED, (), environment=self.env)
        initial = preview(self.source)
        self.assertEqual(initial["emission"]["names"], list(EXPECTED))
        self.assertEqual(applied(original["Examples.associate"]["bodyExpr"], 5, "lambda")[1],
                         ["Semigroup.mul_assoc", 4, ["CommSemigroup.toSemigroup", 4, 3], 2, 1, 0])
        self.assertEqual(applied(original["Examples.exchange"]["bodyExpr"], 4, "lambda")[1],
                         ["CommSemigroup.mul_comm", 3, 2, 1, 0])
        identities = applied(original["Examples.identities"]["bodyExpr"], 3, "lambda")[1]
        monoid = ["CommMonoid.toMonoid", 2, 1]
        self.assertEqual(identities[-2:], [["Monoid.one_mul", 2, monoid, 0], ["Monoid.mul_one", 2, monoid, 0]])
        inherited = applied(original["Examples.inherited"]["bodyExpr"], 5, "lambda")[1]
        semigroup = ["Monoid.toSemigroup", 4, ["CommMonoid.toMonoid", 4, 3]]
        self.assertEqual(inherited[-2:], [["Semigroup.mul_assoc", 4, semigroup, 2, 1, 0],
                                          ["CommMonoid.mul_comm", 4, 3, 2, 1]])
        for endpoint in (initial, recover(initial["emission"])):
            rows = inspect(endpoint["emission"]["code"], EXPECTED, (), environment=self.env)
            for name in EXPECTED:
                self.assertEqual(rows[name]["levelParams"], ["u"])
                self.assertEqual(rows[name]["axioms"], [])
                self.assertEqual(summarize(rows[name]), summarize(original[name]))
            print("  two semigroups", selection(rows["Examples.selectFirst"], monoid=False))
            print("  two monoids", selection(rows["Examples.selectSecond"], monoid=True))

    def test_law_origins(self):
        initial = preview(self.source)
        back = recover(initial["emission"])
        for source, result in ((self.source, initial), (back["source"], back)):
            mir = result["mir"]
            self.assertEqual(mir["extensions"]["algebra"], 1)
            nodes = {n["id"]: n for n in mir["nodes"]}
            spans = {n["id"]: slice(*n["span"]) for n in mir["syntax"]}
            edges = {(e["from"], e["role"], e["to"]) for e in mir["edges"]}
            structures = [n for n in nodes.values() if "algebra" in n]
            self.assertEqual([n["name"] for n in structures], list("pppppqpq"))
            self.assertEqual([n["algebra"]["selected"] for n in structures],
                             [True, True, True, True, True, False, False, True])
            roster = []
            for n in nodes.values():
                if n["kind"] != "algebraUse":
                    continue
                binder = nodes[n["structure"]]
                self.assertIn((n["id"], "refers", binder["id"]), edges)
                self.assertEqual(n["carrier"], binder["algebra"]["carrier"])
                self.assertEqual(nodes[n["carrier"]]["name"], "A")
                written = source.encode()[spans[n["origin"]]].decode()
                if written in ("*", "1"):
                    self.assertTrue(binder["algebra"]["selected"])
                    self.assertEqual(n["field"], "mul" if written == "*" else "one")
                else:
                    self.assertEqual(written, n["form"])
                if n["form"] not in ("operation", "identity"):
                    self.assertIn(dict(name=written, field=n["field"]), binder["algebra"]["laws"])
                    roster.append([binder["name"], n["field"]])
            self.assertEqual(roster, [["p", "mul_assoc"], ["p", "mul_comm"], ["p", "one_mul"],
                                      ["p", "mul_one"], ["p", "mul_assoc"], ["p", "mul_comm"],
                                      ["p", "mul_comm"], ["q", "mul_comm"], ["q", "one_mul"],
                                      ["p", "mul_one"]])
            print("  laws in order", roster)

    def test_missing_choice_and_identity(self):
        for old, new, code in [
            ("  use operation p\n", "", "algebra.ambiguous"),
            ("use operation q", "use operation A", "algebra.choice"),
            ("semigroup p on A", "semigroup p on B", "algebra.carrier"),
            ("p.associativity(a, b, c)", "p.associativity(a, b)", "algebra.arity"),
            ("a * b * c", "1 * b * c", "algebra.identity"),
            ("p.commutativity(a, b)", "p.leftIdentity(a)", "algebra.identity"),
            ("p.commutativity(a, b)", "a.commutativity(a, b)", "algebra.structure"),
        ]:
            changed = self.source.replace(old, new, 1)
            [issue] = preview(changed, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], code)
            print("  rejected", code, changed.encode()[slice(*issue["span"])].decode().strip())
        out = preview(self.source)["emission"]
        for old, new in [
            ("(«q» : _root_.CommSemigroup «A»)", "[«q» : _root_.CommSemigroup «A»]"),
            ("«q».mul «q».one", "«p».mul «q».one"),
            ("«q».mul «q».one", "«q».mul «p».one"),
        ]:
            self.assertIn(old, out["code"])
            payload = encode({"module": out["module"], "code": out["code"].replace(old, new)})
            refused = json.loads(command([PREVIEW, "library-import"], expected=2, payload=payload))
            self.assertEqual((refused["state"], refused["emission"]), ("rejected", None))
            print("  refused inconsistent projection", new)

    def test_swapped_structure(self):
        # A first choice still needs p's operation even when q is introduced last.
        first, rest = self.source.split("theorem selectFirst")
        selected, last = rest.split("theorem selectSecond")
        changed = selected.replace("use operation p", "use operation q")
        swapped = changed.replace("q.operation", "p.operation").replace(
            "p.commutativity", "q.commutativity", 1)
        swapped = swapped.replace("second part\n    by q.", "second part\n    by p.")

        def candidate(block):
            source = first + "theorem selectFirst" + block + "theorem selectSecond" + last
            return recover(preview(source)["emission"])["emission"]["code"]

        # Changing only the operation leaves p's proof attached to q's product.
        trial = subprocess.run(["lean", "--stdin"], input=candidate(changed), text=True,
                               env=self.env, capture_output=True, timeout=180)
        self.assertEqual(trial.returncode, 1)
        self.assertIn("error: type mismatch", trial.stdout)
        self.assertIn("CommSemigroup.mul_comm", trial.stdout)
        print("  wrong owner", trial.stdout.strip()[:360])
        # A consistent switch is well typed. It still changes the statement.
        rows = inspect(candidate(swapped), EXPECTED, (), environment=self.env)
        with self.assertRaisesRegex(ValueError, "Changed operation selection"):
            selection(rows["Examples.selectFirst"], monoid=False)
        print("  well-typed change of selected structure excluded")
