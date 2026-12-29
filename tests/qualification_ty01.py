"""TY01 • Abstract functions at the reference and regenerated Lean endpoints."""

import json
import subprocess
import unittest

from tests.formal_audit import encode
from tests.formal_functions import (check_composition, composition_artifacts, inspect,
                                    preview, recover)
from tests.formal_reference import ROOT
from tests.formal_scalars import PREVIEW, command


EXAMPLE = ROOT / "docs/milestones/Composition.lath"
NAME = "Examples.compose"


def checked(code):
    return inspect(code, {NAME: "definition"}, composition_artifacts(NAME))[NAME]


class Functions(unittest.TestCase):
    def setUp(self):
        self.source = EXAMPLE.read_text(encoding="utf-8")
        self.reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")

    def test_capture_and_unbound_levels(self):
        for old, new, diagnostic in [
            ("g(f(x))", "x ↦ g(f(x))", "scope.duplicate"),
            ("let x : A", "let f : A", "scope.duplicate"),
            ("Type(u)", "Type(z)", "scope.universe"),
            ("Type(v)", "Type(A)", "scope.universe"),
            ("g(f(x))", "compose(f, g, x)", "scope.unknown"),
        ]:
            with self.subTest(new=new):
                [issue] = preview(self.source.replace(old, new), accepted=False)["diagnostics"]
                self.assertEqual(issue["code"], diagnostic)
                print("  rejected", new, diagnostic, issue["span"])

    def test_composition(self):
        original = checked(self.reference)
        baseline = check_composition(original)
        result = preview(self.source)
        self.assertEqual(result["emission"]["names"], [NAME])
        imported = recover(result["emission"])
        for endpoint in (result, imported):
            observed = checked(endpoint["emission"]["code"])
            self.assertEqual(check_composition(observed), baseline)
            self.assertEqual(observed["statement"], original["statement"])
        print("  ordered composition", original["statement"], original["proof"])

    def test_domains_and_origins(self):
        initial = preview(self.source)
        recovered = recover(initial["emission"])
        for result, source in [(initial, self.source), (recovered, recovered["source"])]:
            mir = result["mir"]
            self.assertEqual(mir["extensions"], {"libraryProofs": 1, "libraryDefinitions": 1})
            nodes = {n["id"]: n for n in mir["nodes"]}
            ranges = {n["id"]: slice(*n["span"]) for n in mir["syntax"]}
            [definition] = [n for n in nodes.values() if n["kind"] == "declaration"]
            self.assertEqual((definition["form"], definition["name"]), ("define", NAME))
            arguments = [nodes[e["to"]] for e in mir["edges"]
                         if e["from"] == definition["id"] and e["role"] == "argument"]
            data = source.encode()
            domains = [(a["form"], data[ranges[a["domain"]]].decode()) for a in arguments]
            self.assertEqual(domains, [("implicit", "Type(u)"), ("implicit", "Type(v)"),
                                       ("implicit", "Type(w)"), ("let", "A → B"),
                                       ("let", "B → C"), ("let", "A")])
            self.assertEqual(data[ranges[definition["result"]]], b"C")
            self.assertEqual(data[ranges[definition["value"]]], b"g(f(x))")
            generated = result["emission"]["code"].encode()
            at = 0
            for item in result["emission"]["mapping"]:
                lo, hi = item["lean"]
                self.assertEqual(at, lo)
                self.assertLess(lo, hi)
                self.assertEqual(ranges[item["origin"]], slice(*item["span"]))
                at = hi
            self.assertEqual(at, len(generated))
            [value] = [i for i in result["emission"]["mapping"]
                       if i["origin"] == definition["value"]]
            self.assertEqual(generated[slice(*value["lean"])].decode(), "(«g» («f» «x»))\n")
            print("  domains", domains, "value", value["span"])

    def test_reordering_and_changed_universe(self):
        for old, new in [
            ("let f : A → B\n  let g : B → C", "let g : B → C\n  let f : A → B"),
            ("Type(w)", "Type(v)"),
        ]:
            altered = preview(self.source.replace(old, new))
            row = checked(recover(altered["emission"])["emission"]["code"])
            with self.assertRaisesRegex(ValueError, "Changed universe order|Changed composition type"):
                check_composition(row)
            print("  well-typed alternative excluded", row["statement"])
        code = preview(self.source)["emission"]["code"]
        for foreign in [code.replace("def «compose»", "axiom «compose»"), code + "#check Nat\n"]:
            payload = encode({"module": "Examples.Composition", "code": foreign})
            rejected = json.loads(command([PREVIEW, "library-import"], expected=2, payload=payload))
            self.assertEqual((rejected["state"], rejected["emission"]), ("rejected", None))
            self.assertEqual(rejected["diagnostics"][0]["code"], "library.unsupported")

    def test_swapped_domain(self):
        for old, new, span in [("g : B → C", "g : A → C", "f(x)"),
                               ("f : A → B", "f : C → B", "x"),
                               ("type C", "type B", "g(f(x))")]:
            changed = self.source.replace(old, new)
            [issue] = preview(changed, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], "type.mismatch")
            self.assertEqual(changed.encode()[slice(*issue["span"])].decode(), span)
            print("  rejected", new, "at", span, issue["span"])
        altered = self.reference.replace("g : B → C", "g : A → C")
        check = subprocess.run(["lean", "--stdin"], input=altered, text=True,
                               capture_output=True, timeout=120)
        self.assertEqual(check.returncode, 1)
        self.assertIn("error: application type mismatch", check.stdout)
        self.assertIn("f x\nhas type\n  B : Type v", check.stdout)
        self.assertIn("but is expected to have type\n  A : Type u", check.stdout)
