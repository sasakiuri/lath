"""RP01. Compare a checked two-link proof with an independent Lean calculation."""

import unittest

from tests.formal_scalars import ScalarChecks, compare_declaration


class SquareBound(ScalarChecks, unittest.TestCase):
    example = "SquareBound"
    name = "IspMinimal.le_of_sq_le"
    signature = "∀ {a b : ℝ}, 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b"

    def test_absolute_value_calculation(self):
        r, reference, result = self.check_roundtrip()
        compare_declaration(self, reference, result)
        for name in ("le_abs_self", "abs_le_of_sq_le_sq", "abs", "Trans.trans"):
            self.assertIn(name, result["dependencies"])
        first, second = r["reading"]["decisions"]
        self.assertEqual(first["candidate"], "absolute value bound")
        self.assertEqual(second["candidate"], "comparison of squares h hb")
        self.assertEqual([p["sourceName"] for p in second["premises"]], ["h", "hb"])
        self.assertIn("implicit a", r["reconstructed"])

    def test_explicit_parameters(self):
        self.check_change("implicit a, b", "let a, b")

    def test_missing_or_reversed_premises(self):
        self.check_mutations([
            ("  assume hb : 0 ≤ b\n", "", "scope.unbound"),
            ("a ^ 2 ≤ b ^ 2", "b ^ 2 ≤ a ^ 2", "proof.absolute_value"),
            ("0 ≤ b", "b ≤ 0", "proof.nonnegative_bound"),
            ("show a ≤ b", "show b ≤ a", "proof.chain_goal"),
            ("comparison of squares h hb", "comparison of squares hb h", "proof.nonnegative_bound"),
            ("|a|", "|b|", "proof.absolute_value"),
            ("ℝ", "ℕ", "type.mismatch"),
        ])
