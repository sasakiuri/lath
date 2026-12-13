"""Structural wording in Lath and its correspondence with the Lean subset."""

import unittest

from lath.check import analyze, materialize
from lath.editor import inspect_step
from lath.model import ParseError
from lath.syntax import parse, render

BOUND = """theorem bound
  let a, b, c ∈ ℝ
  assume first : a ≤ b
  assume second : b < c
  show a < c
proof
  calculation
    a ≤ b  by first
      < c  by automatic reasoning
end
"""

SPLIT = (
    BOUND.partition("  calculation")[0]
    + """  cases first
  case strict inequality smaller
    calculation
      a < b  by smaller
        < c  by second
  case equality equal
    calculation
      a = b  by equal
        < c  by second
end
"""
)

INDUCTION = """theorem successor_bound
  show ∀ n : ℕ, n ≤ n + 1
proof
  take n
  induction n
  case zero
    calculation
      0 ≤ 0 + 1  by automatic reasoning
  case successor k previous
    calculation
      k + 1 ≤ k + 1 + 1  by automatic reasoning
end
"""


def legacy(text: str) -> str:
    return (
        text.replace("calculation", "calc")
        .replace("case strict inequality", "case lt")
        .replace("case equality", "case eq")
        .replace("case successor", "case succ")
        .replace("by automatic reasoning", "by auto")
    )


class VocabularyTests(unittest.TestCase):
    def test_legacy_input_and_canonical_output(self):
        for source in [BOUND, SPLIT, INDUCTION]:
            with self.subTest(source=source):
                doc = parse(source)
                old = parse(legacy(source))
                self.assertEqual(old, doc)
                self.assertEqual(render(old), source)
                self.assertEqual(analyze(doc, source)["diagnostics"], [])

    def test_both_conversion_directions_preserve_proof_steps(self):
        for source, lean_fragment in [
            (BOUND, "  calc\n    a ≤ b := first"),
            (SPLIT, "  rcases lt_or_eq_of_le first with smaller | equal\n  · calc"),
            (INDUCTION, "  | succ k previous =>\n    calc"),
        ]:
            with self.subTest(source=source):
                doc = parse(source)
                lean = render(doc, lean=True)
                self.assertIn(lean_fragment, lean)
                self.assertNotIn("automatic reasoning", lean)
                self.assertEqual(render(parse(legacy(source)), lean=True), lean)
                imported = parse(lean, lean=True)
                self.assertEqual(imported, materialize(doc))
                self.assertEqual(render(parse(render(imported)), lean=True), lean)
                with self.assertRaises(ParseError):
                    parse(lean.replace("calc", "calculation"), lean=True)

    def test_step_and_branch_identifiers_remain_stable(self):
        requested = inspect_step(BOUND, "bound", "s2")
        self.assertEqual(requested["reason"], "auto")
        self.assertEqual(requested["goal"], "b < c")
        self.assertEqual(requested["completion"]["status"], "found")
        for target, label in [("s1", "lt"), ("s3", "eq")]:
            self.assertEqual(inspect_step(SPLIT, "bound", target)["branch"], label)
        successor = inspect_step(INDUCTION, "successor_bound", "s2")
        self.assertEqual(successor["branch"], "succ")
        self.assertEqual(successor["assumptions"], {"previous": "k ≤ k + 1"})

    def test_malformed_branches_report_the_expected_wording(self):
        for original, fragment, replacement, expected in [
            (BOUND, "calculation", "calculate", "calculation"),
            (SPLIT, "case strict inequality", "case inequality", "case strict inequality"),
            (SPLIT, "case equality", "case strict inequality", "case equality"),
            (SPLIT, "calculation", "calculating", "calculation"),
            (INDUCTION, "case successor k previous", "case successor k", "case successor"),
        ]:
            with self.subTest(fragment=fragment), self.assertRaises(ParseError) as error:
                parse(original.replace(fragment, replacement, 1))
            self.assertIn(expected, error.exception.expected)
            self.assertEqual(error.exception.line, original.partition(fragment)[0].count("\n") + 1)

    def test_writing_out_the_reason_cannot_strengthen_an_assumption(self):
        changed = BOUND.replace("assume second : b < c", "assume second : b ≤ c")
        diagnostic = analyze(parse(changed), changed)["diagnostics"][0]
        self.assertEqual(diagnostic["code"], "proof.unresolved")
        self.assertEqual(diagnostic["source"]["line"], 9)
        self.assertEqual(diagnostic["expected"], "b < c")
