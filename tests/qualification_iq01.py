"""IQ01 • Compare exact real order proofs, factor signs and their source identities."""

import unittest

from lath.backend import ALLOWED, LeanWorker, checked_result
from tests import qualification_explicit as explicit
from tests import qualification_h01 as choices
from tests import qualification_h02 as editor
from tests.formal_scalars import EXAMPLES, proposition
from tests.qualification_w01 import replay
from tools.spec_mir import export, validate


LATH = EXAMPLES / "SignedOrder.lath"
LEAN = LATH.with_suffix(".lean")
RULES = {
    "leftPositive": "mul_lt_mul_of_pos_left",
    "rightPositive": "mul_lt_mul_of_pos_right",
    "leftNegative": "mul_lt_mul_of_neg_left",
    "rightNegative": "mul_lt_mul_of_neg_right",
    "leftNonnegative": "mul_le_mul_of_nonneg_left",
    "rightNonnegative": "mul_le_mul_of_nonneg_right",
    "leftNonpositive": "mul_le_mul_of_nonpos_left",
    "rightNonpositive": "mul_le_mul_of_nonpos_right",
    "possiblyZero": "mul_le_mul_of_nonneg_right",
    "atZero": "mul_le_mul_of_nonneg_right",
    "sumWeak": "add_le_add",
    "sumStrict": "add_lt_add",
    "sumStrictFirst": "add_lt_add_of_lt_of_le",
    "sumStrictSecond": "add_lt_add_of_le_of_lt",
    "productWeak": "mul_le_mul",
    "productStrictFirst": "mul_lt_mul",
    "productStrictSecond": "mul_lt_mul_of_pos_of_nonneg",
    "differenceFactor": "mul_lt_mul_of_pos_left",
}
CHAINS = {
    "productWeak": "a * c ≤ b * c ≤ b * d",
    "productStrictFirst": "a * c < b * c ≤ b * d",
    "productStrictSecond": "a * c < a * d ≤ b * d",
}


def examples():
    return {s.split()[1]: s + "\n" for s in LATH.read_text().strip().split("\n\n")}


class SignedOrder(unittest.TestCase):
    def test_roundtrip(self):
        reader = explicit.ExplicitTests()
        saved = {p: p.read_bytes() for p in (LATH, LEAN)}
        direct = replay(LEAN)
        expected = direct["original"]["evidence"]["result"]
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(RULES), [], ALLOWED)
        self.assertEqual([row["name"] for row in expected["declarations"]], list(RULES))
        for row in expected["declarations"]:
            name = row["name"]
            self.assertIn(RULES[name], row["dependencies"])
            print(" ", name, row["type"], proposition(row), flush=True)
        for path, result in [(LEAN, direct), (LATH, replay(LATH))]:
            self.assertEqual((result["status"], result["class"], result["verified"]),
                             ("converted", "natural", True))
            self.assertEqual(result["source"].encode(), saved[path])
            self.assertFalse(result["dependsOnRetainedSource"])
            self.assertEqual(result["fidelity"]["proofStructure"], "checked")
            self.assertNotIn("by Lean", result["reconstructed"])
            imported = result["import"] if path == LATH else result["original"]
            reader.compare_result(expected, imported["evidence"]["result"])
            endpoints = [(result["replay"], result["reconstructed"])]
            if path == LATH:
                endpoints.append((result["original"], saved[path].decode()))
            for report, text in endpoints:
                reader.compare_report(report, expected, text, path.name)
                graph = report["resolution"]["mir"]
                validate(graph, text, unit=path.name)
                self.assertTrue(graph == export(text, unit=path.name))
                self.assertEqual([t["links"][t["root"]]["rule"] for t in report["derivations"]],
                                 list(RULES.values()))
            print(" ", path.name, len(RULES), "exact proofs, no retained source", flush=True)
        self.assertEqual({p: p.read_bytes() for p in saved}, saved)

    def test_kernel_controls(self):
        with LeanWorker(timeout=240) as worker:
            def check(statement):
                code = "import Mathlib.Data.Real.Basic\n\ntheorem claim " + statement + "\n"
                return worker.request("verify", dict(code=code, names=["claim"]))

            header = "(x y c : ℝ) (h : x < y) "
            for text in [
                header + "(hc : 0 ≤ c) : x * c < y * c := mul_lt_mul_of_pos_right h hc",
                header + "(hc : c < 0) : c * x < c * y := mul_lt_mul_of_neg_left h hc",
                header + "(hc : 0 < x) : x * c < y * c := mul_lt_mul_of_pos_right h hc",
                "(x y : ℝ) (h : x < y) : x * 0 < y * 0 := mul_lt_mul_of_pos_right h (le_refl _)",
                "(a b c d : ℝ) (h : a < b) (k : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) "
                ": a * c < b * d := mul_lt_mul h k hc hb",
            ]:
                result = check(text)
                self.assertEqual(result["status"], "rejected")
                self.assertTrue(result["diagnostics"])
                print("  Lean rejected", text, flush=True)
            counter = "(x y : ℝ) : ¬ (x * 0 < y * 0) := by simp"
            result = check(counter)
            self.assertEqual(result["status"], "accepted", result["diagnostics"])
            print("  Lean checked", counter, flush=True)

    def test_missing_signs(self):
        source = examples()
        changes = [
            ("leftPositive", "0 < c", "0 ≤ c", "0 < c"),
            ("leftNegative", "c < 0", "0 < c", "c < 0"),
            ("rightNegative", "c < 0", "c ≤ 0", "c < 0"),
            ("leftNonpositive", "c ≤ 0", "0 ≤ c", "c ≤ 0"),
            ("rightNonnegative", "0 ≤ c", "0 ≤ x", "0 ≤ c"),
            ("productStrictFirst", "0 < c", "0 ≤ c", "0 < c"),
            ("productStrictSecond", "0 ≤ d", "0 ≤ 0", "0 ≤ d"),
            ("productWeak", "0 ≤ b", "0 ≤ d", "0 ≤ b"),
            ("differenceFactor", "0 < b - a", "0 < b", "0 < (b - a)"),
            ("sumStrictFirst", "a < b", "a ≤ b", "c < d"),
        ]
        inputs = [(name, source[name].replace(old, new), needed)
                  for name, old, new, needed in changes]
        inputs.append(("atZero", source["atZero"].replace("≤", "<").replace(
            "nonnegative", "positive"), "0 < 0"))
        queries = [choices.request("inspect", text, "s1", declaration=name, budget=512)
                   for name, text, _ in inputs]
        # A lower bound on c is enough because c < d. The final sign
        # uses both facts and must retain the two proof references.
        linked = source["productStrictSecond"].replace("hd : 0 ≤ d", "hc : 0 ≤ c")
        queries.append(choices.request("inspect", linked, "s1", declaration="productStrictSecond"))
        queries.append(choices.request("inspect", source["leftPositive"], "s1",
                                       declaration="leftPositive", budget=0))
        *results, derived, exhausted = choices.ProofChoices().service(*queries)
        sign = derived["result"]["inequality"]["conditions"][-1]
        self.assertEqual((sign["statement"], sign["rule"]), ("0 ≤ d", "le_of_lt"))
        self.assertEqual([(s["name"], s["statement"]) for s in sign["sources"]],
                         [("hc", "0 ≤ c"), ("second", "c < d")])
        print("  derived 0 ≤ d from hc and second", flush=True)
        self.assertEqual(exhausted["result"]["completion"]["status"], "exhausted")
        self.assertNotIn("inequality", exhausted["result"])
        for (name, text, needed), reply in zip(inputs, results, strict=True):
            view = reply["result"]
            with self.subTest(name=name):
                missing = view["inequality"]["missing"]
                self.assertEqual(missing["statement"], needed)
                self.assertEqual(missing["goal"], view["completion"]["blockedOn"])
                self.assertEqual(view["completion"]["status"], "unresolved")
                self.assertIsNone(view["completion"]["term"])
                self.assertIs(view["verified"], False)
                a, b = view["origin"]
                self.assertEqual(text.encode()[a:b].decode(), view["reason"])
                print(" ", name, "open", needed, "at bytes", a, b, flush=True)

    def test_display(self):
        samples = examples()
        self.assertEqual(list(samples), list(RULES))
        source = ("-- 𝑥 and 𝑦\n" + LATH.read_text()).replace("\n", "\r\n")
        queries = [choices.request("inspect", source, "s1", declaration=name, budget=512)
                   for name in RULES]
        replies = choices.ProofChoices().service(*queries)
        client = editor.ReasonActions()
        self.addCleanup(client.doCleanups)
        client.setUp()
        with client.editor(source, []):
            lines = [i for i, line in enumerate(source.splitlines()) if line.startswith("  by ")]
            for name, line, reply in zip(RULES, lines, replies, strict=True):
                view = reply["result"]
                order = view["inequality"]
                self.assertIs(order["verified"], False)
                self.assertEqual(order["rule"], RULES[name])
                trace = view["completion"]["candidates"][0]["trace"]
                root = trace["links"][trace["root"]]
                self.assertEqual([r["link"] for r in order["conditions"]], root["inputs"])
                premises = {}
                for r in order["conditions"]:
                    self.assertEqual(r["goal"], trace["links"][r["link"]]["goal"])
                    for leaf in r["sources"]:
                        local = trace["links"][leaf["link"]]
                        self.assertEqual(local["source"], leaf["id"])
                        self.assertEqual(local["goal"], view["premises"][leaf["id"]])
                        premises[leaf["name"]] = leaf["statement"]
                stated = dict(row.split("assume ")[1].split(" : ") for row in samples[name].splitlines()
                              if "assume " in row)
                if name == "differenceFactor":
                    stated["gap"] = "0 < (b - a)"
                self.assertEqual(premises, stated, name)
                if name in CHAINS:
                    self.assertEqual(order["chain"], CHAINS[name])
                if name.startswith(("left", "right")):
                    side = "left" if name.startswith("left") else "right"
                    sign = name[len(side):].lower()
                    [factor] = order["factors"]
                    self.assertEqual((order["side"], factor["text"], factor["sign"]), (side, "c", sign))
                    self.assertEqual(order["direction"], "reversed" if sign in ("nonpositive", "negative")
                                     else "preserved")
                if name in ("possiblyZero", "atZero"):
                    self.assertEqual(order["conditions"][0]["rule"], "le_of_lt")
                    self.assertEqual(order["relation"], "≤")
                client.send(editor.packet("textDocument/hover", line, textDocument=dict(uri=client.uri),
                                          position=dict(line=line, character=5)))
                hover = client.answer(line)
                self.assertEqual(hover["data"]["inequality"], order)
                self.assertEqual(hover["data"]["revision"], choices.digest(source))
                self.assertTrue(hover["contents"]["value"].endswith("\n".join(order["lines"])))
                print(" ", name, *order["lines"], flush=True)
