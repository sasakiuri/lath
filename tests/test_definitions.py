import unittest

from lath.editor import inspect_step
from lath.model import ParseError
from lath.syntax import parse, render
from lath.verify import verify
from tests.test_syntax import EXAMPLES

SOURCE = (EXAMPLES / "successor.lath").read_text()


class DefinitionTests(unittest.TestCase):
    def test_roundtrip_and_inspection(self):
        lean = (EXAMPLES / "successor.lean").read_text()
        self.assertEqual(render(parse(SOURCE), lean=True), lean)
        self.assertEqual(render(parse(lean, lean=True)), SOURCE)
        step = inspect_step(SOURCE, "bump_larger", "s2", search=True)
        self.assertEqual(step["writtenGoal"], "x + 1 = bump x")
        self.assertEqual(step["goal"], "x + 1 = x + 1")
        self.assertIn("rfl", [c["reference"] for c in step["candidates"]])

    def test_invalid_function_and_rebinding(self):
        for text in [
            SOURCE.replace("bump x", "other x"),
            SOURCE.replace("bump(x : ℝ) = x", "bump(x : ℝ) = y"),
            SOURCE.replace("let x", "let bump, x"),
            SOURCE + "define f(x : ℝ) = x\n",
        ]:
            with self.subTest(text=text), self.assertRaises(ParseError):
                verify(text)

    def test_changed_body_and_invalid_proof(self):
        result = verify(SOURCE.replace("= x + 1", "= x", 1), against=SOURCE)
        self.assertFalse(result["verified"])
        self.assertFalse(result["definitionsPreserved"])
        self.assertEqual(result["diagnostics"][-1]["code"], "definition.changed")

    def test_no_silent_real_coercion_in_induction(self):
        mixed = """define bump(x : ℝ) = x + 1
theorem mixed
  show ∀ n : ℕ, bump n = bump n
proof
  take n
  calc
    bump n = bump n by rfl
end
"""
        with self.assertRaises(ParseError):
            verify(mixed)
