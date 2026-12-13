"""Local rule tests. Run `python3 -m tests.test_algebra --lean` for a live replay."""

import subprocess
import sys
import unittest
from pathlib import Path

from lath.algebra import HEADS, applications
from lath.model import Relation

# Independent goal fixtures. Each reported application must prove exactly this
# relation from its reported premises, even when another rule also matches.
_GOALS = [
    ("x + y", "=", "y + x"),
    ("x * y", "=", "y * x"),
    ("x + y + z", "=", "x + (y + z)"),
    ("x * y * z", "=", "x * (y * z)"),
    ("x + (y + z)", "=", "y + (x + z)"),
    ("x * (y * z)", "=", "y * (x * z)"),
    ("x + y + z", "=", "x + z + y"),
    ("x * y * z", "=", "x * z * y"),
    ("(x + y) ^ 2", "=", "(x + y) * (x + y)"),
    ("x * (y + z)", "=", "x * y + x * z"),
    ("(x + y) * z", "=", "x * z + y * z"),
    ("2 * x", "=", "x + x"),
    ("x * 2", "=", "x + x"),
    ("x + 0", "=", "x"),
    ("0 + x", "=", "x"),
    ("x * 1", "=", "x"),
    ("1 * x", "=", "x"),
    ("0 * x", "=", "0"),
    ("x * 0", "=", "0"),
    ("0", "<", "1"),
    ("0", "≤", "1"),
    ("x", "<", "x + 1"),
    ("x", "<", "y + x"),
    ("x", "≤", "x + y"),
    ("x", "≤", "y + x"),
    ("x + y", "≤", "z + w"),
    ("x + y", "<", "z + w"),
    ("x * y", "≤", "x * z"),
    ("y * x", "≤", "z * x"),
    ("x * y", "<", "x * z"),
    ("y * x", "<", "z * x"),
    ("0", "<", "x + y"),
    ("0", "≤", "x + y"),
    ("0", "<", "x * y"),
    ("0", "≤", "x * y"),
    ("0", "≤", "(x + y) ^ 2"),
    ("0", "≤", "x * x"),
]


def _examples(domain):
    for left, op, right in _GOALS:
        goal = Relation(left, op, right)
        for rule in applications(goal, domain):
            yield goal, rule


class AlgebraTests(unittest.TestCase):
    def test_coverage(self):
        for domain in ("ℝ", "ℕ"):
            self.assertEqual({rule.name for _, rule in _examples(domain)}, HEADS)
        self.assertFalse(list(applications(Relation("x + y", "=", "y + x"), "other")))

    def test_argument_order_and_parentheses(self):
        goal = Relation("x + y + z", "=", "z + (x + y)")
        (rule,) = applications(goal, "ℝ")
        self.assertEqual(rule.name, "add_comm")
        self.assertEqual(rule.args, ("(x + y)", "z"))
        self.assertEqual(rule.bindings, {"a": "x + y", "b": "z"})
        self.assertEqual(rule.structure, "AddCommMagma")

    def test_structural_matching(self):
        for lhs, rhs in (
            ("x + y", "z + x"),
            ("x + y + z", "x + y + z"),
            ("x ^ 2", "x * y"),
            ("x * (y + z)", "x * y + z * x"),
            ("x + 1", "x"),
            ("x", "x + 0"),
        ):
            with self.subTest(lhs=lhs, rhs=rhs):
                self.assertFalse(list(applications(Relation(lhs, "=", rhs), "ℝ")))

    def test_positivity_is_an_obligation(self):
        candidates = {r.name: r for r in applications(Relation("x", "<", "x + 1"), "ℝ")}
        self.assertEqual(candidates["lt_add_one"].premises, ())
        general = candidates["lt_add_of_pos_right"]
        self.assertEqual(general.args, ("x",))
        self.assertEqual(general.premises, (Relation("0", "<", "1"),))
        (positive,) = applications(general.premises[0], "ℝ")
        self.assertEqual((positive.name, positive.args), ("zero_lt_one", ()))

    def test_matching_preserves_evidence_order(self):
        goal = Relation("x * y + z", "<", "w + z ^ 2")
        matches = {r.name: r for r in applications(goal, "ℕ")}
        self.assertEqual(
            matches["add_lt_add_of_le_of_lt"].premises,
            (Relation("x * y", "≤", "w"), Relation("z", "<", "z ^ 2")),
        )
        (scaled,) = applications(Relation("x * y", "<", "x * z"), "ℝ")
        self.assertEqual(scaled.premises, (Relation("y", "<", "z"), Relation("0", "<", "x")))


def lean_replay():
    """Ask Lean to typecheck every generated application under explicit domains."""
    lines = ["import Mathlib.Data.Real.Basic"]

    def typed(rel, domain):
        return f"({rel.left} : {domain}) {rel.op} {rel.right}"

    for domain in ("ℝ", "ℕ"):
        for goal, rule in _examples(domain):
            names = [f"h{i}" for i in range(len(rule.premises))]
            binders = "".join(
                f" ({name} : {typed(p, domain)})" for name, p in zip(names, rule.premises)
            )
            proof = " ".join((rule.name, *rule.args, *names))
            lines.append(
                f"example (x y z w : {domain}){binders} : {typed(goal, domain)} := {proof}"
            )
    subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DautoImplicit=false",
            "-Dlinter.unusedVariables=false",
            "--stdin",
        ],
        cwd=Path(__file__).resolve().parents[1],
        input="\n".join(lines) + "\n",
        text=True,
        check=True,
        timeout=90,
    )
    print(f"Lean accepted {len(lines) - 1} applications across {len(HEADS)} lemmas.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        lean_replay()
    else:
        unittest.main()
