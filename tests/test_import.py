import unittest

from lath.check import materialize
from lath.model import ParseError
from lath.syntax import parse, render
from lath.verify import verify
from tests.test_check import LARGER
from tests.test_syntax import EXAMPLES

DIRECT = """import Mathlib.Data.Real.Basic

-- Keep the order of the hypotheses.
lemma bound
    (x y z : ℝ)
    (p : x ≤ y) (q : y < z) :
    x < z := by
  exact lt_of_le_of_lt p q -- strict on the right
"""


class ImportTests(unittest.TestCase):
    def test_comments_and_direct_proof(self):
        doc = parse(DIRECT, lean=True)
        lath = render(doc)
        self.assertIn("x < z  by transitivity", lath)
        self.assertEqual(materialize(parse(lath)), doc)
        returned = render(parse(lath), lean=True)
        self.assertIn("-- Keep the order", returned)
        self.assertIn("-- strict on the right", returned)
        self.assertEqual(parse(returned, lean=True), doc)

    def test_direct_variants(self):
        for term in ["lt_of_le_of_lt p q", "by exact lt_of_le_of_lt p q"]:
            with self.subTest(term=term):
                text = DIRECT.replace("by\n  exact lt_of_le_of_lt p q", term)
                self.assertEqual(parse(text, lean=True), parse(DIRECT, lean=True))

    def test_exact_with_witness(self):
        text = (EXAMPLES / "larger.lean").read_text()
        text = text.replace("calc\n    x < x + 1 :=", "exact")
        self.assertEqual(parse(text, lean=True), materialize(parse(LARGER)))

    def test_cannot_ignore_a_second_command(self):
        with self.assertRaises(ParseError):
            parse(DIRECT + "  done\n", lean=True)
        incomplete = DIRECT.replace("lt_of_le_of_lt p q", "sorry")
        self.assertFalse(verify(incomplete, lean=True)["verified"])
