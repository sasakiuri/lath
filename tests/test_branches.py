import unittest

from lath.editor import inspect_step, replace_step
from lath.model import ParseError
from lath.syntax import parse, render
from lath.verify import verify
from tests.test_check import local
from tests.test_syntax import EXAMPLES

SPLIT = (EXAMPLES / "split_bound.lath").read_text()
INDUCT = (EXAMPLES / "step_bound.lath").read_text()


class BranchTests(unittest.TestCase):
    def test_fixtures_and_order(self):
        for name in ("step_bound", "split_bound"):
            lath = (EXAMPLES / f"{name}.lath").read_text()
            lean = (EXAMPLES / f"{name}.lean").read_text()
            self.assertEqual(render(parse(lath), lean=True), lean)
            self.assertEqual(render(parse(lean, lean=True)), lath)

    def test_branch_scope(self):
        second = inspect_step(SPLIT, "split_bound", "s3", search=True)
        self.assertEqual(second["branch"], "eq")
        self.assertEqual(second["assumptions"], {"hab": "a ≤ b", "hbc": "b < c", "heq": "a = b"})
        self.assertIn("heq", [r["reference"] for r in second["candidates"]])
        wrong = replace_step(SPLIT, "split_bound", "s3", "a = b by hlt")
        (diagnostic,) = verify(wrong)["diagnostics"]
        self.assertEqual((diagnostic["code"], diagnostic["step"]), ("proof.unknown_reason", "s3"))
        with self.assertRaises(ParseError):
            replace_step(SPLIT, "split_bound", "s3", "= b by heq")

    def test_both_goals_required(self):
        draft = SPLIT.replace("by heq", "by ?eq")
        result = verify(draft)
        self.assertFalse(result["verified"])
        (hole,) = result["obligations"]
        self.assertEqual(hole["branch"], "eq")
        with self.assertRaises(ParseError):
            parse(SPLIT.partition("case equality")[0] + "end")

    def test_induction_hypothesis(self):
        zero = inspect_step(INDUCT, "step_bound", "s1")
        self.assertEqual(zero["variables"], {})
        self.assertEqual(zero["assumptions"], {})
        draft = INDUCT.replace("monotonicity of the successor", "?ih")
        step = inspect_step(draft, "step_bound", "?ih", search=True)
        self.assertEqual(step["assumptions"], {"ih": "k ≤ k + 1"})
        self.assertEqual(step["variables"], {"k": "ℕ"})
        self.assertEqual(step["candidates"][0]["reference"], "Nat.succ_le_succ ih")
        self.assertEqual(step["branchGoal"], "k + 1 ≤ k + 1 + 1")
        wrong = draft.replace("?ih", "ih")
        self.assertEqual(local(wrong)["diagnostics"][0]["code"], "proof.reason_type_mismatch")

    def test_invalid_elimination(self):
        for text in [
            SPLIT.replace("cases hab", "cases hbc"),
            INDUCT.replace("induction n", "induction x"),
            INDUCT.replace("ℕ", "ℝ"),
        ]:
            with self.subTest(text=text), self.assertRaises(ParseError):
                verify(text)
