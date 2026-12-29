"""AR01 • Distinguish the source of a cast and the premise of a cancellation."""

import unittest

from lath.backend import ALLOWED, LeanWorker, checked_result
from tests import qualification_explicit as explicit
from tests import qualification_h01 as choices
from tests import qualification_h02 as editor
from tests.formal_scalars import EXAMPLES, proposition
from tests.qualification_l01 import facts
from tests.qualification_m01 import instance_heads
from tests.qualification_m02 import request
from tests.qualification_w01 import replay
from tools.spec_mir import export, validate


LATH = EXAMPLES / "RealDivision.lath"
LEAN = LATH.with_suffix(".lean")
CLAIMS = {
    "castFraction": "↑(2 / 4) = ↑(1 / 2)",
    "castEqual": "∀ (x y : ℚ), x = y → ↑x = ↑y",
    "cancelFactor": "∀ (T S : ℝ), S ≠ 0 → T / S * S = T",
    "positiveFactor": "∀ (T S : ℝ), 0 < S → T / S * S = T",
    "zeroDenominator": "∀ (T : ℝ), T / 0 = 0",
    "zeroFactor": "∀ (T : ℝ), T / 0 * 0 = 0",
}
ZERO = "Real.instZero Zero.toOfNat0 "
PRODUCT = "Real.instMul instHMul "
DIVISION = "Real.instDivInvMonoid DivInvMonoid.toDiv instHDiv "
INSTANCES = {
    "castFraction": "Real.instRatCast Rat.instDiv instHDiv " + 3 * "Rat.instOfNat ",
    "castEqual": "Real.instRatCast",
    "cancelFactor": ZERO + PRODUCT + DIVISION,
    "positiveFactor": "Real.instLT " + ZERO + PRODUCT + DIVISION,
    "zeroDenominator": DIVISION + ZERO,
    "zeroFactor": PRODUCT + DIVISION + ZERO,
}
REASONS = ["cross multiplication", "casting equality h", "casting equality h",
           "cancelling denominator h", "cancelling positive denominator h",
           "division by zero", "zero factor"]


class RealDivision(unittest.TestCase):
    def check_graph(self, report, source):
        graph = report["resolution"]["mir"]
        validate(graph, source, unit=report["unit"])
        self.assertTrue(graph == export(source, unit=report["unit"]))
        self.assertEqual(graph["extensions"], dict(realScalars=1, rationalScalars=1))
        nodes = graph["nodes"]
        self.assertEqual([n["signature"] for n in nodes if n.get("op") == "↑"],
                         [["↑", "ℚ", "ℝ"]] * 4)
        self.assertEqual([n["signature"] for n in nodes if n.get("op") == "/"],
                         [["/", t, t, t] for t in ["ℚ"] * 4 + ["ℝ"] * 4])
        self.assertEqual([n["fraction"] for n in nodes if "fraction" in n], [
            dict(written=w, value=["1", "2"]) for w in [["2", "4"], ["1", "2"]] * 2])

    def test_roundtrip(self):
        reader = explicit.ExplicitTests()
        saved = {p: p.read_bytes() for p in (LATH, LEAN)}
        direct = replay(LEAN)
        expected = direct["original"]["evidence"]["result"]
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(CLAIMS), [], ALLOWED)
        self.assertEqual([d["name"] for d in expected["declarations"]], list(CLAIMS))
        for row in expected["declarations"]:
            name = row["name"]
            self.assertEqual(row["type"], CLAIMS[name])
            self.assertEqual(row["axioms"], sorted(ALLOWED))
            self.assertEqual(list(instance_heads(row)), INSTANCES[name].split())
            print(" ", name, proposition(row), row["type"], *instance_heads(row), flush=True)
        for path, result in [(LEAN, direct), (LATH, replay(LATH))]:
            self.assertEqual((result["status"], result["class"], result["verified"]),
                             ("converted", "natural", True))
            self.assertFalse(result["dependsOnRetainedSource"])
            self.assertEqual(result["fidelity"]["proofStructure"], "checked")
            self.assertNotIn("by Lean", result["reconstructed"])
            self.assertEqual(result["source"].encode(), saved[path])
            decisions = result["reading"]["decisions"]
            self.assertEqual([d["candidate"] for d in decisions], REASONS)
            self.assertEqual(decisions[1]["premises"], [])
            for d in decisions[2:5]:
                [premise] = d["premises"]
                self.assertEqual((premise["sourceName"], premise["index"]), ("h", 0))
            imported = result["import"] if path == LATH else result["original"]
            self.assertEqual(imported["status"], "imported")
            reader.compare_result(expected, imported["evidence"]["result"])
            facts(self, result, imported, [("castFraction", "h", 0, 1, "exact")])
            if path == LATH:
                reader.compare_report(result["original"], expected, result["source"], path.name)
                self.check_graph(result["original"], result["source"])
            reader.compare_report(result["replay"], expected, result["reconstructed"], path.name)
            self.check_graph(result["replay"], result["reconstructed"])
            print(" ", path.name, *REASONS, flush=True)
        self.assertEqual({p: p.read_bytes() for p in saved}, saved)

    def test_premises(self):
        context = "  let T, S ∈ ℝ\n"
        goal = "(T / S) * S = T"
        reason = "cancelling denominator"
        mismatch = "proof.scalar"
        h = context + "  assume h : S ≠ 0\n"
        bad = [
            (goal, reason + " h", context, "scope.unbound"),
            (goal, reason + " h", h.replace("S ≠ 0", "T ≠ 0"), mismatch),
            (goal, reason + " h", h.replace("S ≠ 0", "S ≠ 1"), mismatch),
            (goal, "cancelling positive denominator h", h.replace("S ≠ 0", "0 ≤ S"), mismatch),
            ("(T / S) * T = T", reason + " h", h, mismatch),
            ("(T / S) * S = S", reason + " h", h, mismatch),
            ("(T / 0) * 0 = T", reason + " h", h, mismatch),
            ("T / 0 = T", "division by zero", context, mismatch),
            ("(T / 0) * 0 = T", "zero factor", context, mismatch),
            ("(↑x : ℝ) = (↑y : ℝ)", "casting equality h",
             "  let x, y ∈ ℚ\n  assume h : y = x\n", mismatch),
            ("(↑x : ℝ) = (↑y : ℝ)", "casting equality h",
             "  let x, y ∈ ℕ\n  assume h : x = y\n", mismatch),
            ("x = T", "reflexivity", context + "  let x ∈ ℚ\n", "type.mismatch"),
        ]
        requests = [request(g, r, c) for g, r, c, _ in bad]
        requests += [request(goal, reason, context), request("(T / 0) * 0 = T", reason, context)]
        *replies, missing, zero = choices.ProofChoices().service(*requests)
        for (g, r, c, code), reply in zip(bad, replies, strict=True):
            report = reply["result"]
            self.assertEqual((reply["exitCode"], report["verified"], report["state"]),
                             (1, False, "rejected"), (g, r, c))
            self.assertIsNone(report["emission"])
            self.assertIn(code, [d["code"] for d in reply["diagnostics"]], g)
            print(" ", g, r, c.strip().splitlines()[-1], code, flush=True)
        for reply in (missing, zero):
            report = reply["result"]
            self.assertEqual((reply["exitCode"], report["state"], report["verified"]),
                             (1, "incomplete", False))
            self.assertIsNone(report["emission"])
            resolution = report["resolution"]
            [obligation] = resolution["obligations"]
            [s] = [n for n in resolution["mir"]["nodes"] if n["kind"] == "binder" and n["name"] == "S"]
            denominator = ["reference", "ℝ", s["id"]] if reply is missing else ["number", "ℝ", "0"]
            required = ["≠", "Prop", denominator, ["number", "ℝ", "0"]]
            [issue] = reply["diagnostics"]
            self.assertEqual(issue["code"], "proof.nonzero_required")
            self.assertEqual(issue["expected"], required)
            self.assertEqual(obligation["required"], required)
            print("  open", required, flush=True)

    def test_kernel_controls(self):
        with LeanWorker(timeout=240) as worker:
            def check(statement):
                code = "import Mathlib.Data.Real.Basic\n\ntheorem value " + statement + "\n"
                return worker.request("verify", dict(code=code, names=["value"]))

            for statement in (
                "(T S : ℝ) : (T / S) * S = T := div_mul_cancel₀ _",
                "(T S : ℝ) (h : T ≠ 0) : (T / S) * S = T := div_mul_cancel₀ _ h",
                "(T S : ℝ) (h : 0 ≤ S) : (T / S) * S = T := div_mul_cancel₀ _ (ne_of_gt h)",
                "(T : ℝ) : (T / 0) * 0 = T := mul_zero _",
                "(x y : ℚ) (h : y = x) : (↑x : ℝ) = (↑y : ℝ) := congrArg Rat.cast h",
            ):
                r = check(statement)
                self.assertEqual(r["status"], "rejected")
                self.assertTrue(r["diagnostics"])
                print("  Lean rejected", statement, flush=True)
            counter = " : (1 : ℝ) / 0 * 0 ≠ 1 := by rw [mul_zero]; exact zero_ne_one"
            self.assertEqual(check(counter)["status"], "accepted")
            proofs = []
            for label in ("h", "k"):
                statement = "(T S : ℝ) (h k : S ≠ 0) : (T / S) * S = T := div_mul_cancel₀ _ "
                r = check(statement + label)
                self.assertEqual(r["status"], "accepted")
                proofs.append(r["declarations"][0])
            self.assertEqual(proposition(proofs[0]), proposition(proofs[1]))
            with self.assertRaises(AssertionError):
                explicit.compare_declaration(self, *proofs)
            print("  Lean checked 1 / 0 * 0 ≠ 1 and distinguished two nonzero witnesses", flush=True)

    def test_display(self):
        source = ("-- 🧮\n" + LATH.read_text()).replace("\n", "\r\n")
        steps = [("castFraction", "s2", ["2 / 4", "1 / 2"]), ("castEqual", "s1", ["x", "y"])]
        requests = [dict(version=2, method="inspect", params=dict(
            source=source, unit="Main.lath", declaration=name, step=step)) for name, step, _ in steps]
        views = choices.ProofChoices().service(*requests)
        client = editor.ReasonActions()
        self.addCleanup(client.doCleanups)
        client.setUp()
        with client.editor(source, []):
            lines = [i for i, line in enumerate(source.splitlines()) if "by casting equality" in line]
            for line, (_, _, written), reply in zip(lines, steps, views, strict=True):
                self.assertEqual(reply["exitCode"], 0)
                view = reply["result"]
                client.send(editor.packet("textDocument/hover", line, textDocument=dict(uri=client.uri),
                                          position=dict(line=line, character=5)))
                hover = client.answer(line)
                data = hover["data"]
                self.assertEqual(data["step"], view["stepId"])
                self.assertEqual(data["revision"], choices.digest(source))
                self.assertEqual(data["goal"], view["typedGoal"])
                self.assertEqual(data["casts"], view["casts"])
                self.assertEqual(len(data["casts"]), 2)
                for i, operand in enumerate(written, start=2):
                    self.assertEqual(data["casts"][i - 2], {
                        "path": [i], "from": "ℚ", "to": "ℝ", "operand": data["goal"][i][2],
                        "written": operand})
                    self.assertIn(f"Cast {operand} (ℚ → ℝ)", hover["contents"]["value"].splitlines())
                print("  step and editor", view["step"], written, "ℚ → ℝ", flush=True)
