"""AR02 • Audit every polynomial equality, boundary and displayed calculation."""

from copy import deepcopy
from fractions import Fraction
import unittest

from lath.backend import ALLOWED, LeanWorker, checked_result
from tests import qualification_explicit as explicit
from tests import qualification_h01 as choices
from tests import qualification_h02 as editor
from tests.formal_polynomials import audit
from tests.formal_scalars import EXAMPLES, proposition
from tests.qualification_w01 import replay
from tools.spec_mir import export, validate


LATH = EXAMPLES / "Polynomials.lath"
LEAN = LATH.with_suffix(".lean")
SQUARES = EXAMPLES / "LeastSquares.lean"
NAMES = ("oneRow", "rationalRow")
STATEMENT = "(y - t * x) ^ 2 - (y - a * x) ^ 2 = (t - a) * ((t + a) * x ^ 2 - 2 * (x * y))"


def verify(source, budget=512):
    return dict(version=2, method="verify",
                params=dict(source=source, unit=LATH.name, budget=budget))


class PolynomialIdentities(unittest.TestCase):
    def check_derivation(self, report, source):
        graph = report["resolution"]["mir"]
        validate(graph, source, unit=report["unit"])
        self.assertTrue(graph == export(source, unit=report["unit"]))
        names = {n["id"]: n["name"] for n in graph["nodes"] if n["kind"] == "binder"}
        self.assertEqual(len(names), 8)
        code = report["emission"]["code"]
        self.assertNotIn(" by ring", code)
        for trace, typ in zip(report["derivations"], "ℝℚ", strict=True):
            audit(self, trace, typ, names)
            self.assertIn(trace["links"][-1]["term"], code)
            # Alter an internal step, keeping its parent and the theorem unchanged.
            wrong = deepcopy(trace)
            wrong["links"][0]["goal"][3] = ["number", typ, "0"]
            with self.assertRaises(AssertionError):
                audit(self, wrong, typ, names)

    def test_identity(self):
        saved = {p: p.read_bytes() for p in (LATH, LEAN, SQUARES)}
        source = saved[LATH].decode()
        lean = saved[LEAN].decode()
        reference = saved[SQUARES].decode().split("private theorem oneRow", 1)[1].split("\n\n", 1)[0]
        self.assertIn("theorem oneRow" + reference + "\n", lean)
        with LeanWorker(timeout=300) as worker:
            before = worker.request("verify", dict(code=lean, names=list(NAMES)))
        checked_result(before, list(NAMES), [], ALLOWED)
        r = replay(LATH)
        self.assertEqual((r["status"], r["class"], r["verified"]), ("converted", "natural", True))
        self.assertFalse(r["dependsOnRetainedSource"])
        self.assertEqual(r["fidelity"]["proofStructure"], "checked")
        self.assertEqual(r["source"], source)
        self.assertEqual(r["reconstructed"].count("by algebraic normalization"), 2)
        self.assertNotIn("by Lean", r["reconstructed"])
        imported = r["import"]["evidence"]["result"]
        self.assertEqual([d["name"] for d in imported["declarations"]], list(NAMES))
        for old, new, typ in zip(before["declarations"], imported["declarations"], "ℝℚ", strict=True):
            self.assertEqual(old["type"], f"∀ (x y t a : {typ}), {STATEMENT}")
            self.assertEqual(proposition(new), proposition(old))
            self.assertEqual(old["axioms"], new["axioms"])
            self.assertNotEqual(old["bodyExpr"], new["bodyExpr"])
            print("  independent proof", old["name"], proposition(old), old["type"], flush=True)
        for field, text in (("original", source), ("replay", r["reconstructed"])):
            explicit.ExplicitTests().compare_report(r[field], imported, text, LATH.name)
            self.check_derivation(r[field], text)
        self.assertEqual({p: p.read_bytes() for p in saved}, saved)

    def test_bounds(self):
        source = LATH.read_text()
        bad = [
            ("2 * (x * y)", "1 * (x * y)", "derive.unresolved"),
            ("x ^ 2", "x ^ 3", "syntax.unsupported"),
            ("x ^ 2", "x", "derive.unresolved"),
            ("(t - a)", "(a - t)", "derive.unresolved"),
            ("a * x", "a * y", "derive.unresolved"),
        ]
        requests = [verify(source.replace(old, new)) for old, new, _ in bad]
        requests += [verify(source, n) for n in (0, 2, 385, 386)]
        requests += [verify("lemma large\nlet x ∈ ℝ\nshow 17 * x = x + 16 * x\nproof\n"
                            "  by algebraic normalization\nend\n")]
        replies = choices.ProofChoices().service(*requests)
        for (old, new, code), reply in zip(bad, replies[:len(bad)], strict=True):
            report = reply["result"]
            if code == "syntax.unsupported":
                self.assertEqual((reply["exitCode"], report), (2, None))
            else:
                self.assertEqual((reply["exitCode"], report["state"], report["verified"]),
                                 (1, "incomplete", False))
                self.assertIsNone(report["emission"])
            self.assertIn(code, [d["code"] for d in reply["diagnostics"]])
            print(" ", old, "→", new, code, flush=True)
        for n, reply in zip((0, 2, 385), replies[-5:-2], strict=True):
            report = reply["result"]
            self.assertEqual((report["state"], report["verified"]), ("incomplete", False))
            self.assertIsNone(report["emission"])
            [trace] = report["derivations"]
            self.assertEqual((trace["error"], trace["work"], trace["budget"]),
                             ("derive.exhausted", n, n))
            self.assertNotIn("root", trace)
        self.assertTrue(replies[-2]["result"]["verified"])
        self.assertEqual([d["work"] for d in replies[-2]["result"]["derivations"]], [386, 386])
        limit = replies[-1]["result"]
        self.assertEqual((limit["state"], limit["verified"]), ("incomplete", False))
        self.assertEqual(limit["derivations"][0]["error"], "derive.limit")
        self.assertIsNone(limit["emission"])
        print("  open at 0, 2 and 385 units, verified at 386, coefficient limit 16", flush=True)

    def test_counterexamples(self):
        # Each tuple instantiates (x, y, t, a) in both rings.
        samples = [
            ("2 * (x * y)", "1 * (x * y)", (1, 1, 1, 0), 1, 2),
            ("x ^ 2", "x ^ 3", (2, 0, 1, 0), 2, 3),
        ]
        with LeanWorker(timeout=300) as worker:
            for old, new, point, coefficient, power in samples:
                x, y, t, a = map(Fraction, point)
                lhs = (y - t * x) ** 2 - (y - a * x) ** 2
                rhs = (t - a) * ((t + a) * x ** power - coefficient * (x * y))
                self.assertNotEqual(lhs, rhs)
                broken = LEAN.read_text().replace(old, new)
                if old == "x ^ 2":
                    broken = broken.replace("x ^ (2 : ℕ)", "x ^ (3 : ℕ)")
                self.assertEqual(broken.replace(" ^ (3 : ℕ)", " ^ 3").count(new), 2)
                r = worker.request("verify", dict(code=broken, names=list(NAMES)))
                self.assertEqual(r["status"], "rejected")
                self.assertTrue(r["diagnostics"])
                goal = STATEMENT.replace(old, new).replace(" = ", " ≠ ")
                witness = (f"theorem witness : let x : ℚ := {x}; let y : ℚ := {y}; "
                           f"let t : ℚ := {t}; let a : ℚ := {a}; {goal} := by simp [pow_succ]")
                r = worker.request("verify", dict(code="import Mathlib.Data.Real.Basic\n\n" +
                                                   witness + "\n", names=["witness"]))
                self.assertEqual(r["status"], "accepted", r["diagnostics"])
                print("  Lean witness", point, lhs, "≠", rhs, flush=True)

    def test_inspection(self):
        source = ("-- 𝑥 and 𝑦\n" + LATH.read_text()).replace("\n", "\r\n")
        requests = [choices.request("inspect", source, "s1", declaration=name) for name in NAMES]
        requests.append(choices.request("inspect", source, "s1", declaration=NAMES[0], budget=385))
        *views, exhausted = choices.ProofChoices().service(*requests)
        self.assertEqual(exhausted["result"]["completion"]["status"], "exhausted")
        self.assertNotIn("calculation", exhausted["result"])
        client = editor.ReasonActions()
        self.addCleanup(client.doCleanups)
        client.setUp()
        with client.editor(source, []):
            lines = [i for i, line in enumerate(source.splitlines()) if "by algebraic normalization" in line]
            for name, line, reply in zip(NAMES, lines, views, strict=True):
                self.assertEqual(reply["exitCode"], 0)
                view = reply["result"]
                self.assertEqual(view["declaration"], name)
                trace = view["completion"]["candidates"][0]["trace"]
                chain = view["calculation"]
                self.assertEqual(len(chain), 11)
                self.assertEqual([r["reverse"] for r in chain], [False] * 6 + [True] * 5)
                endpoint = trace["goal"][2]
                for row in chain:
                    link = trace["links"][row["link"]]
                    self.assertEqual(row["rule"], link["rule"])
                    start, end = (3, 2) if row["reverse"] else (2, 3)
                    self.assertEqual(endpoint, link["goal"][start])
                    endpoint = link["goal"][end]
                self.assertEqual(endpoint, trace["goal"][3])
                for left, right in zip(chain, chain[1:]):
                    self.assertEqual(left["to"], right["from"])
                client.send(editor.packet("textDocument/hover", line, textDocument=dict(uri=client.uri),
                                          position=dict(line=line, character=5)))
                hover = client.answer(line)
                self.assertEqual(hover["data"]["calculation"], chain)
                self.assertEqual(hover["data"]["revision"], choices.digest(source))
                self.assertEqual(hover["contents"]["value"].splitlines()[-11:],
                                 ["  = " + row["to"] for row in chain])
                print(" ", name, "11 outer equalities, ordered sum", chain[5]["to"], flush=True)
