"""Replay synthesized normalization proofs with python3 -m tests.test_normalize --lean."""

import subprocess
import sys
import unittest
from pathlib import Path

from lath.model import Relation
from lath.normalize import normalize_equality
from lath.rules import Budget, Exhausted
from lath.syntax import parse_step

_EXAMPLES = [
    ("x + (y + z)", "z + (x + y)"),
    ("x + y + z", "z + y + x"),
    ("x * y * z", "z * y * x"),
    ("x * (y + 0) + (z + 0)", "z + y * x"),
    ("x * y + z * x", "x * (y + z)"),
    ("(x + y) ^ 2", "x ^ 2 + (x * y + y * x) + y ^ 2"),
    ("(x + y) ^ 2", "x ^ 2 + 2 * x * y + y ^ 2"),
    ("x * 2 + y * 2", "2 * (y + x)"),
    ("x * (y + z)", "y * x + z * x"),
    ("x ^ 2 + y + z + x ^ 2", "x * x + x * x + (z + y)"),
    ("(x + 1) * (1 + y)", "y + 1 + x * y + x"),
    ("(1 + 0) + x", "x + 1"),
    ("(x * 0 + y) * (1 + 0)", "y"),
    ("(x + 1) * 0 + y", "0 + y"),
    ("x * (y + 0)", "y * x"),
    ("x", "x"),
]


class NormalizationTests(unittest.TestCase):
    def test_rewrite_trace(self):
        for left, right in _EXAMPLES:
            with self.subTest(left=left, right=right):
                goal = Relation(left, "=", right)
                budget = Budget(512)
                proof, trace = normalize_equality(goal, budget.spend)
                self.assertEqual(trace[-1]["goal"], str(goal))
                self.assertEqual(trace[-1]["term"], proof)
                self.assertEqual(parse_step(f"{goal} := {proof}", None, 1, lean=True).reason, proof)
                self.assertEqual(len(trace), budget.work)
                known = {}
                for step in trace:
                    self.assertEqual([known[p] for p in step["evidence"]], step["premises"])
                    known[step["term"]] = step["goal"]
                self.assertEqual(normalize_equality(goal, Budget(512).spend), (proof, trace))

    def test_inconclusive(self):
        for goal in (
            Relation("x + y", "≤", "y + x"),
            Relation("x + y", "=", "x * y"),
            Relation("x + y + x", "=", "x + y"),
            Relation("x * (y + z)", "=", "x * y + z"),
        ):
            with self.subTest(goal=goal):
                self.assertIsNone(normalize_equality(goal, Budget(512).spend))

    def test_work_limit_is_observable(self):
        with self.assertRaises(Exhausted):
            normalize_equality(Relation("a + b + c", "=", "c + a + b"), Budget(1).spend)

    def test_large_expansions_stop(self):
        large = " * ".join(["(x + y)"] * 16)
        budget = Budget(4096)
        self.assertIsNone(normalize_equality(Relation(large, "=", "x"), budget.spend))
        self.assertLess(budget.work, 512)


def lean_replay():
    lines = ["import Mathlib.Data.Real.Basic"]
    for domain in ("ℝ", "ℕ"):
        for left, right in _EXAMPLES:
            proof, _ = normalize_equality(Relation(left, "=", right), Budget(512).spend)
            lines.append(f"example (x y z : {domain}) : {left} = {right} := {proof}")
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
    print(f"Lean accepted {len(lines) - 1} normalization proofs.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        lean_replay()
    else:
        unittest.main()
