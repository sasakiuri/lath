import unittest
from unittest.mock import patch

from lath.check import materialize
from lath.model import ParseError, Relation
from lath.syntax import parse, parse_step, render
from tests.test_syntax import EXAMPLES

LARGER = """theorem larger
  show ∀ x ∈ ℝ, ∃ y ∈ ℝ, x < y
proof
  take x
  choose y = x + 1
  clearly x < y
end
"""
SINCE = LARGER.replace("clearly x < y", "since 0 < 1\n    x < x + 1\n  therefore x < y")
DIRECT = "import Mathlib.Data.Real.Basic\n\ntheorem refl_ex (x : ℝ) : x = x := "


class ShortcutTests(unittest.TestCase):
    def test_named_choice_is_substituted_in_the_body(self):
        for word in ["clearly", "obviously", "therefore"]:
            with self.subTest(word=word):
                doc = parse(LARGER.replace("clearly", word))
                (step,) = doc[0].steps
                self.assertEqual(step.goal, Relation("x", "<", "x + 1"))
                self.assertEqual(step.reason, "auto")
                output = render(doc)
                self.assertIn("choose y = x + 1\n  clearly x < y", output)
                self.assertEqual(parse(output), doc)
        for bad in [LARGER.replace("choose y", "choose x"), LARGER.replace("  take x\n", "")]:
            with self.assertRaises(ParseError):
                parse(bad)

    def test_since_records_a_separate_premise(self):
        doc = parse(SINCE)
        (step,) = doc[0].steps
        self.assertEqual(step.premise, Relation("0", "<", "1"))
        self.assertEqual((step.premise_line, step.line), (6, 7))
        output = render(doc)
        self.assertIn("since 0 < 1\n    x < x + 1\n  therefore x < y", output)
        self.assertEqual(parse(output), doc)
        for bad in [
            SINCE.replace("therefore x < y", "therefore x ≤ y"),
            SINCE.replace("    x < x + 1\n", ""),
            SINCE.replace("  therefore x < y\n", ""),
        ]:
            with self.subTest(bad=bad), self.assertRaises(ParseError):
                parse(bad)

    def test_no_implicit_correction_in_output(self):
        for source in [
            LARGER.replace("clearly x < y", "clearly x ≤ y"),
            SINCE.replace("x < x + 1", "x ≤ x + 1").replace("therefore x < y", "therefore x ≤ y"),
        ]:
            doc = parse(source)
            self.assertEqual(parse(render(doc)), doc)

    def test_only_lean_output_needs_automatic_steps_expanded(self):
        explicit = parse((EXAMPLES / "larger.lean").read_text(), lean=True)
        automatic = parse(LARGER)
        with patch("lath.check.materialize", return_value=explicit) as materialize:
            self.assertEqual(parse(render(automatic)), automatic)
            self.assertEqual(parse(render(explicit, lean=True), lean=True), explicit)
            materialize.assert_not_called()
            output = render(automatic, lean=True, budget=17)
            materialize.assert_called_once_with(automatic, budget=17)
            self.assertNotIn("auto", output)
            self.assertEqual(parse(output, lean=True), explicit)


class LeanSubsetTests(unittest.TestCase):
    def test_glyph_aliases_are_lath_only(self):
        for glyph in ["×", "·"]:
            term = f"x {glyph} x"
            lath = LARGER.replace("x + 1", term)
            self.assertEqual(parse(lath)[0].actions[1].term, "x * x")
            for source in [
                DIRECT.replace("x = x", f"{term} = {term}") + "rfl",
                DIRECT + f"by\n  calc\n    {term} = {term} := rfl",
                DIRECT + f"mul_comm ({term}) x",
                (EXAMPLES / "larger.lean").read_text().replace("x + 1", term),
            ]:
                with self.subTest(source=source), self.assertRaises(ParseError):
                    parse(source, lean=True)
        split = (EXAMPLES / "split_bound.lean").read_text()
        self.assertEqual(parse(split, lean=True), parse(split + "-- × ·", lean=True))

    def test_automatic_or_embedded_tactics_are_not_explicit_proofs(self):
        for reason in [
            "auto",
            "auto x",
            "foo (by sorry)",
            "foo (by exact h)",
            "foo #eval 1",
            "foo (h",
        ]:
            for prefix in ["", "by exact ", "by\n  exact ", "by\n  calc\n    x = x := "]:
                with self.subTest(reason=reason, prefix=prefix), self.assertRaises(ParseError):
                    parse(DIRECT + prefix + reason, lean=True)
        for hole in ["sorry", "admit", "?unknown"]:
            doc = parse(DIRECT + "by exact " + hole, lean=True)
            self.assertEqual(doc[0].steps[0].reason, hole)

    def test_supported_nested_applications(self):
        for reason in [
            "Eq.trans (Eq.symm hx) hy",
            "congr (congrArg Add.add hx) hy",
            "sq_nonneg (x + y)",
        ]:
            step = parse_step("x = x := " + reason, None, 1, lean=True)
            self.assertEqual(step.reason, reason)
        with self.assertRaises(ParseError):
            parse_step("_wrong = x := rfl", "x", 1, lean=True)


class NaturalSyntaxTests(unittest.TestCase):
    def test_natural_parameters_and_premises(self):
        source = """theorem natural_bound
  let a, b ∈ ℕ
  assume h : a ≤ b
  show a ≤ b
proof
  calculation
    a ≤ b  by h
end
"""
        doc = parse(source)
        self.assertEqual(doc[0].claim.domain, "ℕ")
        lean = render(doc, lean=True)
        self.assertIn("(a b : ℕ) (h : a ≤ b)", lean)
        self.assertEqual(render(parse(lean, lean=True)), source)
        for mixed in ["(a : ℝ) (b : ℕ)", "(a : ℕ) (b : ℝ)"]:
            with self.assertRaises(ParseError):
                parse(lean.replace("(a b : ℕ)", mixed), lean=True)
        for prefix in ["∀ x : ℝ, ", "∀ n : ℕ, "]:
            with self.assertRaises(ParseError):
                parse(source.replace("show ", "show " + prefix))

    def test_closed_natural_goal_for_induction_base(self):
        source = """theorem zero_case
  show (0 : ℕ) ≤ 0 + 1
proof
  calculation
    0 ≤ 0 + 1  by Nat.zero_le _
end
"""
        doc = parse(source)
        self.assertEqual(doc[0].claim.domain, "ℕ")
        lean = render(doc, lean=True)
        self.assertIn("theorem zero_case : (0 : ℕ) ≤ 0 + 1 := by", lean)
        self.assertIn("0 ≤ 0 + 1 := Nat.zero_le _", lean)
        imported = render(parse(lean, lean=True))
        self.assertEqual(materialize(parse(imported)), doc)
        self.assertEqual(render(parse(imported), lean=True), lean)


class CastSyntaxTests(unittest.TestCase):
    def test_comparisons_in_both_directions(self):
        for op, lemma in [("<", "Nat.cast_lt"), ("≤", "Nat.cast_le"), ("=", "Nat.cast_inj")]:
            natural = f"n {op} m + 1"
            real = f"(↑n : ℝ) {op} (↑(m + 1) : ℝ)"
            for suffix, fact, goal in [("mpr", natural, real), ("mp", real, natural)]:
                reason = f"{lemma}.{suffix} h"
                source = f"""theorem lift_bound
  let n, m ∈ ℕ
  assume h : {fact}
  show {goal}
proof
  calculation
    {goal}  by {reason}
end
"""
                with self.subTest(reason=reason):
                    doc = parse(source)
                    self.assertEqual(doc[0].claim.domain, "ℕ")
                    self.assertEqual(doc[0].steps[0].reason, reason)
                    lean = render(doc, lean=True)
                    self.assertIn(f"{goal} := {reason}", lean)
                    imported = render(parse(lean, lean=True))
                    self.assertEqual(materialize(parse(imported)), doc)
                    self.assertEqual(render(parse(imported), lean=True), lean)

    def test_membership_cannot_stand_in_for_a_type_ascription(self):
        source = """theorem invalid
  let n ∈ ℕ
  show (↑n ∈ ℝ) = (↑n : ℝ)
proof
  clearly (↑n : ℝ) = (↑n : ℝ)
end
"""
        with self.assertRaises(ParseError):
            parse(source)
