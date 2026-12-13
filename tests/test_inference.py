"""Check the trust boundary and the mathematical reasons behind automatic proofs."""

import unittest
from unittest.mock import patch

from lath.check import analyze, materialize, naturalize
from lath.editor import inspect_step
from lath.model import ParseError
from lath.syntax import parse, render
from lath.verify import verify
from tests.test_check import local
from tests.test_shortcuts import LARGER, SINCE
from tests.test_syntax import EXAMPLES


def completion(source, budget=512):
    report = analyze(parse(source), source, budget=budget)
    return report["declarations"][-1]["steps"][0]["completion"]


def claim(goal, facts="", domain="ℝ"):
    return f"""theorem result
  let x, y, z ∈ {domain}
{facts}  show {goal}
proof
  clearly {goal}
end
"""


class InferenceTests(unittest.TestCase):
    def test_prose_requires_a_derivation(self):
        simple = completion(LARGER)
        self.assertEqual(simple["term"], "lt_add_one x")
        self.assertEqual(simple, completion(LARGER))
        guided = completion(SINCE)
        self.assertEqual(guided["term"], "lt_add_of_pos_right x zero_lt_one")
        self.assertEqual([s["goal"] for s in guided["inferences"]], ["0 < 1", "x < x + 1"])
        last = guided["inferences"][-1]
        self.assertEqual(last["premises"], ["0 < 1"])
        self.assertEqual(last["bindings"], {"a": "x", "b": "1"})
        self.assertIn("AddLeftStrictMono", last["structure"])
        self.assertFalse(guided["candidates"][0]["verified"])
        self.assertFalse(local(SINCE)["declarations"][0]["steps"][0]["assumptions"])

    @patch("lath.verify._run_lean")
    def test_invalid_premise_and_mismatched_goal_fail_closed(self, run):
        for text in [
            SINCE.replace("0 < 1", "1 < 0"),
            SINCE.replace("0 < 1", "x = x"),
            SINCE.replace("0 < 1", "x < x + 1"),
            LARGER.replace("choose y = x + 1", "choose y = x"),
            claim("x < x"),
        ]:
            with self.subTest(text=text):
                report = verify(text)
                self.assertFalse(report["verified"])
                self.assertTrue(report["obligations"])
                self.assertEqual(report["diagnostics"][0]["code"], "proof.unresolved")
                with self.assertRaises(ValueError):
                    render(parse(text), lean=True)
        run.assert_not_called()

    def test_budget_and_negative_evidence(self):
        cost = completion(SINCE)["work"]
        self.assertEqual(completion(SINCE, cost)["status"], "found")
        for limit in (0, cost - 1):
            result = completion(SINCE, limit)
            self.assertEqual(result["status"], "budget_exhausted")
            self.assertEqual(result["work"], limit)
            self.assertIsNone(result["term"])
        for bad in (-1, 4097, True):
            with self.assertRaises(ValueError):
                completion(SINCE, bad)
        text = claim("x < x + y")
        report = inspect_step(text, "result", "s1", search=True)
        self.assertEqual(report["completion"]["status"], "unresolved")
        self.assertTrue(any(c["remaining"] == ["0 < y"] for c in report["candidates"]))
        proof = completion(claim("x < x + y", "  assume h : 0 < y\n"))
        self.assertEqual(proof["term"], "lt_add_of_pos_right x h")

    def test_scope_and_reuse_of_earlier_witnesses(self):
        source = """theorem two_steps
  show ∀ x ∈ ℝ, ∃ y ∈ ℝ, ∃ z ∈ ℝ, y < z
proof
  take x
  choose y = x + 1
  choose z = y + 1
  clearly y < z
end
"""
        self.assertFalse(local(source)["diagnostics"])
        self.assertIn("refine ⟨x + 1 + 1, ?_⟩", render(parse(source), lean=True))
        calc = source.replace("clearly y < z", "calc\n    y < z by auto")
        self.assertEqual(materialize(parse(calc)), materialize(parse(source)))
        explicit = calc.replace("by auto", "by lt_add_one y")
        self.assertEqual(parse(explicit), materialize(parse(source)))
        swapped = LARGER.replace("∀ x ∈ ℝ, ∃ y", "∃ y ∈ ℝ, ∀ x").replace(
            "take x\n  choose y = x + 1", "choose y = x + 1\n  take x"
        )
        self.assertEqual(local(swapped)["diagnostics"][0]["code"], "scope.witness")
        with self.assertRaises(ValueError):
            render(parse(swapped), lean=True)

    def test_structural_lean_import_and_lossless_fallback(self):
        samples = [
            ("x + y = y + x", "add_comm x y", "commutativity of addition"),
            ("x * y * z = x * (y * z)", "mul_assoc x y z", "associativity of multiplication"),
            ("x ^ 2 = x * x", "pow_two x", "definition of a square"),
            ("x < x + 1", "lt_add_one x", "adding one"),
        ]
        for goal, proof, method in samples:
            source = (
                f"import Mathlib.Data.Real.Basic\ntheorem result (x y z : ℝ) : {goal} := {proof}\n"
            )
            explicit = parse(source, lean=True)
            natural = naturalize(explicit)
            self.assertIn(f"{goal}  by {method}", render(natural))
            self.assertEqual(materialize(natural), explicit)
            self.assertEqual(naturalize(explicit, budget=0), explicit)
        explicit = parse(render(parse(SINCE), lean=True), lean=True)
        self.assertIn("since 0 < 1", render(naturalize(explicit)))
        # A second, equally well-typed assumption must not silently replace h2.
        alternate = claim("x < x + y", "  assume h1 : 0 < y\n  assume h2 : 0 < y\n").replace(
            "clearly x < x + y", "calc\n    x < x + y by lt_add_of_pos_right x h2"
        )
        self.assertFalse(local(alternate)["diagnostics"])
        self.assertEqual(naturalize(parse(alternate)), parse(alternate))
        self.assertTrue(local(alternate.replace("right x h2", "right y h2"))["diagnostics"])

    def test_nested_consequences_and_definitions(self):
        source = (EXAMPLES / "semantic" / "reasoning.lath").read_text()
        report = local(source)
        self.assertFalse(report["diagnostics"])
        square, ordered, positive, binomial = [d["steps"][0] for d in report["declarations"]]
        self.assertIn("square", square["writtenGoal"])
        self.assertEqual(square["completion"]["term"], "pow_two (x + y)")
        self.assertIn("Eq.symm p", ordered["completion"]["term"])
        self.assertEqual(positive["completion"]["term"], "lt_add_of_pos_right x (mul_pos hu hv)")
        self.assertGreater(len(binomial["completion"]["inferences"]), 10)
        self.assertEqual(local(render(naturalize(materialize(parse(source)))))["diagnostics"], [])

    def test_homogeneous_domains_and_standard_embedding(self):
        source = (EXAMPLES / "semantic" / "maps.lath").read_text()
        self.assertFalse(local(source)["diagnostics"])
        code = render(parse(source), lean=True)
        self.assertIn("Nat.cast_lt.mpr h", code)
        self.assertIn("Nat.cast_le.mp h", code)
        for bad in [
            source.replace("let m, n ∈ ℕ", "let m, n ∈ ℝ"),
            source.replace("(↑n : ℝ)", "n"),
        ]:
            with self.assertRaises(ParseError):
                local(bad)
        lift = claim("(↑1 : ℝ) < (↑x : ℝ)", "  assume h : 1 < x\n", "ℕ")
        self.assertIn("(↑(1 : ℕ) : ℝ)", render(parse(lift), lean=True))
        helper = claim("x = x", domain="ℕ").replace("result", "identityNat")
        bad = claim("x = x").replace("clearly x = x", "calc\n    x = x by identityNat x y z")
        self.assertEqual(local(helper + bad)["diagnostics"][0]["code"], "proof.unknown_reason")

    def test_prior_universal_matches_compound_argument_in_binder_order(self):
        source = """theorem translate
  let a, b ∈ ℝ
  assume h : a ≤ b
  show ∀ t ∈ ℝ, a + t ≤ b + t
proof
  take t
  clearly a + t ≤ b + t
end
""" + claim("x + z * z ≤ y + z * z", "  assume p : x ≤ y\n")
        term = "translate x y p (z * z)"
        self.assertEqual(completion(source)["term"], term)
        self.assertEqual(local(source)["declarations"][-1]["dependencies"], ["translate"])
        self.assertEqual(local(render(materialize(parse(source))))["diagnostics"], [])
        incomplete = source.replace("clearly a + t ≤ b + t", "calc\n    a + t ≤ b + t by ?later")
        self.assertNotIn(term, [hit["reference"] for hit in completion(incomplete)["candidates"]])

    def test_equality_transport(self):
        for goal in ["x + z = y + z", "z * x = z * y", "x ^ 2 = y ^ 2"]:
            proof = completion(claim(goal, "  assume h : x = y\n"))
            self.assertIn("congrArg", proof["term"])
            self.assertEqual(proof["inferences"][-1]["goal"], goal)
        self.assertEqual(completion(claim("x + y ≤ y + x"))["term"], "le_of_eq (add_comm x y)")
