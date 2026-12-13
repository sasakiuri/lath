import unittest
from dataclasses import replace

from lath.definitions import unfold
from lath.model import Definition, ParseError, Relation
from lath.syntax import parse
from lath.terms import Expr, expr, match
from tests.test_syntax import EXAMPLES


class TermTests(unittest.TestCase):
    def test_grouping_and_precedence(self):
        for source, expected in [
            ("a+b+c", "a + b + c"),
            ("a + (b+c)", "a + (b + c)"),
            ("(a+b)×c·d", "(a + b) * c * d"),
            ("a*(b*c)", "a * (b * c)"),
            ("f(x+y)^2+3*z", "f (x + y) ^ 2 + 3 * z"),
            ("(x^2)^2", "(x ^ 2) ^ 2"),
            ("bump (bump 42)", "bump (bump 42)"),
            ("((x))", "x"),
        ]:
            with self.subTest(source=source):
                parsed = expr(source)
                self.assertEqual(str(parsed), expected)
                self.assertEqual(expr(expected), parsed)

    def test_simultaneous_substitution(self):
        term = expr("bump x + (x + y) ^ 2")
        self.assertEqual(term.names(), {"x", "y"})
        values = {"x": expr("y + z"), "y": expr("0"), "bump": expr("42")}
        self.assertEqual(term.subst(values), expr("bump (y + z) + (y + z + 0) ^ 2"))

    def test_matching_is_structural(self):
        initial = {"y": expr("y")}
        actual = expr("(u + 1) * (u + 1)")
        self.assertEqual(match(expr("x * x"), actual, initial), {**initial, "x": expr("u + 1")})
        self.assertIsNone(match(expr("x * x"), expr("u * v"), initial))
        self.assertIsNone(match(expr("x * y"), actual, initial))
        self.assertIsNone(match(expr("f x + 1"), expr("g x + 1"), initial))
        self.assertIsNone(match(expr("x + 1"), expr("x + 2"), initial))
        self.assertEqual(initial, {"y": expr("y")})

    def test_reject_incomplete_and_unsupported_input(self):
        for bad in [
            "",
            "(",
            "x)",
            "x+",
            "x^3",
            "x^2^2",
            "g x y",
            "2 x",
            "-1",
            "x -- ignored",
            "x := 2",
            "by sorry",
            "a\n#eval 0",
            "x.y",
            "x / 2",
            "?hole",
            "x; y",
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                expr(bad)
        with self.assertRaises(ValueError):
            Expr("name", "x\n#eval 0")

    def test_bounded_parse_and_substitution(self):
        for bad in ["(" * 1000 + "x" + ")" * 1000, "x+" * 500 + "x", "1" * 5000]:
            with self.assertRaises(ValueError):
                expr(bad)
        value = expr("x")
        with self.assertRaises(ValueError):
            for _ in range(20):
                value = expr("x * x").subst({"x": value})

    def test_unfold_nested_calls(self):
        doc = parse((EXAMPLES / "successor.lath").read_text())
        theorem = doc[0]
        square = Definition("square", "v", "v ^ 2", 1)
        step = replace(
            theorem.steps[0],
            goal=Relation("x", "<", "square (bump x) + 1"),
            premise=Relation("bump x", "=", "x + 1"),
            premise_line=4,
        )
        changed = replace(
            doc, definitions=(*doc.definitions, square), theorems=(replace(theorem, steps=(step,)),)
        )
        expanded = unfold(changed)[0].steps[0]
        self.assertEqual(expanded.goal.right, "(x + 1) ^ 2 + 1")
        self.assertEqual(expanded.line, step.line)
        self.assertEqual(expanded.premise, Relation("x + 1", "=", "x + 1"))
        self.assertEqual(expanded.premise_line, 4)
        for body in ("square v", "1", "v + other"):
            with self.subTest(body=body), self.assertRaises(ParseError):
                unfold(replace(doc, definitions=(replace(square, body=body),), theorems=()))


class CastTermTests(unittest.TestCase):
    def test_substitution_in_typed_embedding(self):
        cast = expr("(↑n:ℝ)")
        self.assertEqual(cast, Expr("cast", args=(expr("n"),)))
        self.assertEqual(str(cast), "(↑n : ℝ)")
        self.assertEqual(cast.names(), {"n"})
        lifted = cast.subst({"n": expr("m + 1")})
        self.assertEqual(str(lifted), "(↑(m + 1) : ℝ)")
        self.assertEqual(expr(str(lifted)), lifted)
        self.assertEqual(match(cast, lifted, {}), {"n": expr("m + 1")})
        self.assertIsNone(match(cast, expr("n"), {}))

    def test_reject_implicit_and_nested_casts(self):
        for bad in [
            "↑n",
            "(↑n)",
            "(↑n : ℕ)",
            "(n : ℝ)",
            "(↑n + 1 : ℝ)",
            "(↑(↑n : ℝ) : ℝ)",
            "(↑n : ℝ) + 1",
            "f (↑n : ℝ)",
            "(↑n : ℝ) ^ 2",
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                expr(bad)
