"""Replay the semantic examples with the pinned Lean and Mathlib versions."""

import unittest

from lath.verify import roundtrip
from tests.test_syntax import EXAMPLES


class SemanticLeanTests(unittest.TestCase):
    def test_examples_and_cast_source_types(self):
        examples = EXAMPLES / "semantic"
        text = "\n".join(
            (examples / f"{name}.lath").read_text() for name in ["reasoning", "maps", "larger"]
        )
        text += (examples / "clearly.lath").read_text().replace("larger", "directWitness")
        text += """theorem transport
  let a, b ∈ ℝ
  assume h : a = b
  show a ^ 2 = b ^ 2
proof
  clearly a ^ 2 = b ^ 2
end

theorem embedConstant
  let n ∈ ℕ
  assume h : 1 < n
  show (↑1 : ℝ) < (↑n : ℝ)
proof
  clearly (↑1 : ℝ) < (↑n : ℝ)
end
"""
        result = roundtrip(text)
        self.assertTrue(result["verified"], result["before"]["lean"].get("message"))
        self.assertTrue(result["proofPreserved"])
        self.assertTrue(result["axiomsPreserved"])
        terms = result["before"]["lean"]["expansions"]
        self.assertIn("@lt_add_of_pos_right", terms["larger"])
        self.assertIn("@zero_lt_one Real", terms["larger"])
        self.assertIn("@lt_add_one", terms["directWitness"])
        self.assertIn("@Nat.cast_lt", terms["embed"])
        self.assertIn("embed (@OfNat.ofNat Nat 1", terms["embedConstant"])
        self.assertEqual(result["before"]["declarations"][-1]["dependencies"], ["embed"])
        self.assertNotIn("⋯", terms["binomial"])
