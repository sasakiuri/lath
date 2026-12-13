"""Check method selection, proof identity and the explicit backend boundary."""

import json
import subprocess
import sys
import unittest
from unittest.mock import patch

from lath.algebra import HEADS
from lath.check import analyze, materialize
from lath.editor import inspect_step, replace_step
from lath.inference import CAST_HEADS
from lath.mir import export
from lath.model import ParseError
from lath.rules import _RULES
from lath.syntax import IMPORT, parse, render
from lath.verify import verify
from lath.vocabulary import METHODS, method_for
from tests.test_algebra import _examples
from tests.test_syntax import EXAMPLES


def proof(goal, reason, *assumptions):
    facts = "".join(f"  assume h{i} : {fact}\n" for i, fact in enumerate(assumptions))
    return (
        f"theorem result\n  let x, y, z, w ∈ ℝ\n{facts}  show {goal}\nproof\n  by {reason}\nend\n"
    )


def lean(body):
    return f"{IMPORT}\n\ntheorem result (x y : ℝ) : {body}\n"


class MethodTests(unittest.TestCase):
    def test_catalog_coverage_and_algebraic_applications(self):
        expected = (
            set(_RULES)
            | HEADS
            | CAST_HEADS
            | {"Nat.zero_le", "Nat.succ_le_succ", "congr", "normalization"}
        )
        self.assertEqual(set().union(*METHODS.values()), expected)
        self.assertEqual(sum(map(len, METHODS.values())), len(expected))
        # Verify each concrete law against its goal, including applications
        # with overlapping patterns and the implicit positivity of one.
        for goal, rule in _examples("ℝ"):
            if goal.left == "0" and goal.right == "1":
                continue  # No variable to determine the type of this real comparison.
            required = [p for p in rule.premises if str(p) != "0 < 1"]
            with self.subTest(goal=str(goal), rule=rule.name):
                source = proof(goal, method_for(rule.name), *required)
                doc = parse(source)
                explicit = materialize(doc)
                self.assertEqual(explicit[0].steps[0].reason.split()[0], rule.name)
                emitted = render(doc, lean=True)
                self.assertEqual(materialize(parse(render(parse(emitted, lean=True)))), explicit)
        for relation, method in [("<", "positivity"), ("≤", "nonnegativity")]:
            text = f"theorem one\n  show (0 : ℕ) {relation} 1\nproof\n  by {method} of one\nend"
            self.assertIn(":= zero_", render(parse(text), lean=True))

    def test_named_methods_cannot_use_unrelated_evidence(self):
        methods = [
            ("x < x", "reflexivity"),
            ("x = y", "reflexivity"),
            ("x ≤ y", "symmetry"),
            ("x = y", "transitivity"),
            ("x * z = y + z", "congruence"),
            ("x + y = y + x", "commutativity of multiplication"),
            ("x ^ 2 = x * x", "multiplicative identity"),
            ("x < x + y", "adding one"),
            ("x = y", "algebraic normalization"),
        ]
        with patch("lath.verify._run_lean") as backend:
            for goal, method in methods:
                with self.subTest(method=method, goal=goal):
                    result = verify(proof(goal, method, goal))
                    self.assertFalse(result["verified"])
                    self.assertEqual(result["diagnostics"][0]["code"], "proof.unresolved")
                    self.assertIn(method, result["diagnostics"][0]["message"])
                    self.assertEqual(result["obligations"][0]["method"], method)
                    self.assertIsNone(result["obligations"][0]["completion"]["term"])
            backend.assert_not_called()

    def test_automatic_subproofs_are_visible_and_bounded(self):
        text = proof("x + z = y + z", "congruence", "x = y")
        item = inspect_step(text, "result", "s1", search=True)
        self.assertEqual(item["method"], "congruence")
        self.assertEqual(item["candidates"][0]["method"], "congruence")
        self.assertFalse(item["candidates"][0]["verified"])
        step = export(parse(text), text)["declarations"][0]["proof"]["branches"][0]["steps"][0]
        self.assertEqual(step["method"], "congruence")
        self.assertEqual(step["refs"], ["result.h1"])
        self.assertEqual(step["term"], "congr (congrArg Add.add h0) rfl")
        self.assertEqual(step["inferences"][-1]["premises"][1]["op"], "=")
        failed = verify(text, budget=item["completion"]["work"] - 1)
        self.assertFalse(failed["verified"])
        self.assertEqual(failed["diagnostics"][0]["code"], "proof.search_limit")
        self.assertFalse(verify(text, budget=0)["verified"])
        self.assertIn("by Lean congr ", render(materialize(parse(text)), budget=0))

    def test_missing_premise_and_edit_in_context(self):
        bad = proof("x = y", "symmetry", "x = y")
        item = inspect_step(bad, "result", "s1", search=True)
        self.assertEqual(item["completion"]["status"], "unresolved")
        self.assertEqual(item["candidates"][0]["remaining"], ["y = x"])
        self.assertEqual(item["candidates"][0]["method"], "symmetry")
        self.assertEqual(item["diagnostics"][0]["source"]["reasonColumn"], 6)
        source = bad.replace("by symmetry", "by ?reason -- retain").replace("\n", "\r\n")
        fixed = replace_step(source, "result", "?reason", "by h0")
        self.assertEqual(fixed, source.replace("?reason", "h0"))
        self.assertEqual(analyze(parse(fixed))["diagnostics"], [])
        with self.assertRaises(ParseError):
            replace_step(source, "result", "?reason", "by h0\n  assume extra : x < y")

    def test_named_witness_cannot_change_the_method_phrase(self):
        text = """theorem chooseSquare
  show ∀ x ∈ ℝ, ∃ square ∈ ℝ, square ^ 2 = square * square
proof
  take x
  choose square = x + 1
  by definition of a square
end
"""
        self.assertIn(":= pow_two (x + 1)", render(parse(text), lean=True))


class ImportVocabularyTests(unittest.TestCase):
    def test_lean_reflexivity_layouts_and_explicit_mode(self):
        for term in [
            "rfl",
            "by rfl",
            "by\n  rfl",
            "by exact rfl",
            "by\n  calc\n    x = x := by rfl",
        ]:
            with self.subTest(term=term):
                doc = parse(lean("x = x := " + term), lean=True)
                natural = render(doc)
                self.assertIn("x = x  by reflexivity", natural)
                self.assertEqual(materialize(parse(natural)), doc)
                self.assertIn("by Lean rfl", render(doc, explicit=True))
        self.assertIn("by Lean rfl", render(parse(lean("x = y := rfl"), lean=True)))

    def test_invalid_context_cannot_justify_a_mathematical_reading(self):
        for body in ("z = z := rfl", "0 = 0 := rfl", "x + z = z + x := add_comm x z"):
            with self.subTest(body=body):
                doc = parse(lean(body), lean=True)
                reprinted = render(doc)
                self.assertIn("by Lean " + body.split(":= ")[1], reprinted)
                self.assertEqual(parse(reprinted), doc)
                self.assertTrue(analyze(doc)["diagnostics"])

    def test_explicit_reference_is_distinct_from_method(self):
        text = lean("x = y := Other.proof x y")
        doc = parse(text, lean=True)
        natural = render(doc)
        self.assertIn("by Lean Other.proof x y", natural)
        self.assertEqual(parse(natural), doc)
        self.assertEqual(verify(natural)["lean"]["status"], "not_run")
        for reason in ["by sorry", "admit", "by exact h0", "(by rfl)", "?hole", "abc #eval 1"]:
            with self.subTest(reason=reason), self.assertRaises(ParseError):
                parse(proof("x = x", "Lean " + reason))
        # The original proof deliberately uses the second, equivalent hypothesis.
        original = proof("x = y", "Eq.symm h1", "y = x", "y = x")
        imported = render(parse(render(parse(original), lean=True), lean=True))
        self.assertIn("by Lean Eq.symm h1", imported)
        self.assertEqual(materialize(parse(imported)), parse(original))

    def test_contextual_names_and_comments_survive(self):
        code = (
            IMPORT + "\n-- rfl Eq.symm calc\n"
            "theorem keep (x y : ℝ) (symmetry : x < y) : x < y := symmetry\n"
        )
        doc = parse(code, lean=True)
        output = render(doc)
        self.assertIn("by Lean symmetry", output)
        self.assertIn("-- rfl Eq.symm calc", output)
        self.assertEqual(materialize(parse(output)), doc)
        self.assertIn(":= symmetry", render(parse(output), lean=True))

    def test_proof_composition_can_be_algebraic_normalization(self):
        text = (EXAMPLES / "semantic" / "reasoning.lath").read_text()
        original = parse(render(parse(text), lean=True), lean=True)
        converted = render(original)
        self.assertIn("by algebraic normalization", converted)
        self.assertNotIn("by Lean", converted)
        self.assertEqual(materialize(parse(converted)), original)

    def test_public_commands(self):
        def invoke(*args):
            return subprocess.check_output([sys.executable, "-m", "lath", *args], text=True)

        source = EXAMPLES / "semantic" / "methods.lath"
        path = str(source.with_suffix(".lean"))
        self.assertEqual(invoke("from-lean", path), source.read_text())
        self.assertIn("by Lean Eq.symm totalValue", invoke("from-lean", path, "--explicit"))
        self.assertEqual(invoke("format", str(source)), source.read_text())
        response = json.loads(invoke("search", str(source), "next_below_limit", "s4"))
        self.assertEqual(response["method"], "transitivity")
        self.assertEqual(response["completion"]["term"], "lt_of_le_of_lt upperBound margin")
