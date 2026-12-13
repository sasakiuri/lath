"""Check every built-in rule against the actual Lean library."""

import unittest

from lath.verify import roundtrip
from tests.test_check import BOUND
from tests.test_reasons import direct


class LeanReasonTests(unittest.TestCase):
    def test_builtin_rules_and_earlier_lemma(self):
        text = BOUND + direct("strict_bound a b c hab hbc").replace(
            "theorem strict_bound", "theorem reuse"
        )
        for i, (first, second, conclusion, rule) in enumerate(
            [
                ("≤", "<", "<", "lt_of_le_of_lt"),
                ("<", "≤", "<", "lt_of_lt_of_le"),
                ("<", "<", "<", "lt_trans"),
                ("≤", "≤", "≤", "le_trans"),
                ("=", "=", "=", "Eq.trans"),
            ]
        ):
            text += f"""theorem join{i}
  let x, y, z ∈ ℝ
  assume p : x {first} y
  assume q : y {second} z
  show x {conclusion} z
proof
  calc
    x {conclusion} z by {rule} p q
end
"""
        text += """theorem mixed
  let x, y, z ∈ ℝ
  assume p : y = x
  assume q : y < z
  show x < z + 1
proof
  calc
    x = x by rfl
      = y by Eq.symm p
      ≤ y by le_refl y
      ≤ z by le_of_lt q
      < z + 1 by lt_add_one z
      = z + 1 by rfl
end
"""
        report = roundtrip(text)
        self.assertTrue(report["verified"], report)
        self.assertTrue(report["proofPreserved"])
        self.assertEqual(len(report["after"]["lean"]["axioms"]), 8)
