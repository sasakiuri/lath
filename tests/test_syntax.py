import unittest
from pathlib import Path

from lath.check import materialize
from lath.model import ParseError
from lath.syntax import parse, render

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


class SyntaxTests(unittest.TestCase):
    def test_independent_fixtures_roundtrip(self):
        for name in ["strict_bound", "larger"]:
            lath = (EXAMPLES / f"{name}.lath").read_text()
            lean = (EXAMPLES / f"{name}.lean").read_text()
            with self.subTest(name=name):
                self.assertEqual(materialize(parse(lath)), parse(lean, lean=True))
                self.assertEqual(render(parse(lath), lean=True), lean)
                self.assertEqual(render(parse(lean, lean=True)), lath)

    def test_unsupported_lean_is_not_discarded(self):
        text = (EXAMPLES / "strict_bound.lean").read_text()
        for extra in ["axiom fake : False", "def f := 0", "/- unsupported block -/", "  done"]:
            with self.subTest(extra=extra), self.assertRaises(ParseError) as error:
                parse(text + extra, lean=True)
            self.assertEqual(error.exception.line, 7)

    def test_missing_input(self):
        for path in EXAMPLES.glob("*.lath"):
            lines = path.read_text().splitlines()
            # A standalone definition is a complete document.
            if lines[0].startswith("define "):
                lines = lines[
                    next(i for i, line in enumerate(lines) if line.startswith("theorem ")) :
                ]
            for n in range(len(lines)):
                with self.subTest(n=n), self.assertRaises(ParseError):
                    parse("\n".join(lines[:n]))

    def test_omission_needs_a_predecessor(self):
        text = (EXAMPLES / "strict_bound.lath").read_text()
        self.assertEqual(parse(text)[0].steps[1].goal.left, "b")
        with self.assertRaises(ParseError):
            parse(text.replace("a ≤ b  by", "≤ b  by"))

    def test_hidden_line_breaks_in_comments(self):
        text = (EXAMPLES / "strict_bound.lath").read_text().rstrip()
        for sep in ("\r", "\x85", "\u2028", "\u2029"):
            with self.subTest(sep=sep), self.assertRaises(ParseError):
                parse(text + " -- comment" + sep + "theorem unfinished")

    def test_partial_claim_is_available_on_proof_error(self):
        text = (EXAMPLES / "strict_bound.lath").read_text()
        with self.assertRaises(ParseError) as error:
            parse(text.partition("by hab")[0])
        self.assertEqual(error.exception.line, 8)
        self.assertEqual(error.exception.parsed_claim, parse(text)[0].claim)

    def test_ascii_alias_and_lemma_keyword(self):
        text = (EXAMPLES / "strict_bound.lath").read_text()
        self.assertEqual(parse(text), parse(text.replace("≤", "<=").replace("theorem", "lemma")))
