import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import call, patch

from lath.editor import edit, inspect_step, replace_step
from lath.model import ParseError
from lath.syntax import parse
from tests.test_check import BOUND

SIMPLE = """theorem next_real
  let x ∈ ℝ
  show x < x + 1
proof
  clearly x < x + 1  -- preserve me
end
"""


class NaturalEditorTests(unittest.TestCase):
    def test_shortcuts_preserve_surrounding_text(self):
        for head in ("clearly", "obviously", "therefore"):
            with self.subTest(head=head):
                text = SIMPLE.replace("clearly", head) + BOUND
                result = replace_step(text, "next_real", "line:5", "therefore x < x + 1")
                self.assertEqual(result, text.replace(head, "therefore"))
                self.assertEqual(parse(text), parse(result))

    def test_explicit_proof_in_place_of_a_shortcut(self):
        text = (SIMPLE + BOUND).replace("\n", "\r\n")
        for spelling, reason in [("automatic reasoning", "auto"), ("lt_add_one x", "lt_add_one x")]:
            with self.subTest(spelling=spelling):
                step = f"x < x + 1  by {spelling}"
                result = replace_step(text, "next_real", "s1", step)
                self.assertEqual(
                    result, text.replace("clearly x < x + 1", f"calculation\r\n    {step}")
                )
                self.assertEqual(parse(result)[0].steps[0].reason, reason)

    def test_invalid_shortcuts_do_not_change_the_manuscript(self):
        for bad in (
            "clearly",
            "therefore q",
            "obviously x <",
            "clearly x < x + 1 -- hide",
            "clearly x < x + 1\u2028",
            "clearly x < x + 1\nend",
            "since 0 < 1",
            "assume h : x < x + 1",
        ):
            with self.subTest(bad=bad), self.assertRaises(ParseError):
                replace_step(SIMPLE, "next_real", "s1", bad)

    def test_since_cannot_drop_its_premise_or_move_the_conclusion(self):
        text = SIMPLE.replace(
            "clearly x < x + 1", "since 0 < 1\n    x < x + 1\n  therefore x < x + 1"
        )
        with self.assertRaises(ParseError):
            replace_step(text, "next_real", "s1", "x < x")

    def test_search_returns_the_completion_and_its_budget(self):
        result = inspect_step(SIMPLE, "next_real", "s1", search=True)
        self.assertEqual(result["candidates"], result["completion"]["candidates"])
        self.assertEqual(result["completion"]["status"], "found")
        limited = inspect_step(SIMPLE, "next_real", "s1", search=True, budget=0)
        self.assertEqual(limited["completion"]["work"], 0)
        self.assertNotEqual(limited["completion"]["status"], "found")

    @patch("lath.editor.verify")
    def test_edit_uses_one_budget_for_both_revisions(self, verify):
        verify.return_value = {
            "declarations": [],
            "verified": False,
            "lean": {"status": "not_run"},
        }
        with TemporaryDirectory() as directory:
            path = Path(directory) / "example.lath"
            path.write_text(SIMPLE)
            edit(path, "next_real", "s1", "obviously x < x + 1", budget=8)
            self.assertEqual(path.read_text(), SIMPLE)
        self.assertEqual(
            verify.call_args_list,
            [
                call(SIMPLE, budget=8),
                call(SIMPLE.replace("clearly", "obviously"), against=SIMPLE, budget=8),
            ],
        )
