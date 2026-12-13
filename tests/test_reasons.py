import unittest

from lath.check import candidates, resolve
from lath.editor import inspect_step
from lath.model import Relation
from lath.syntax import parse
from tests.test_check import BOUND, HELPER, local


def direct(reason):
    return BOUND.replace("a ≤ b  by hab\n      < c  by hbc", f"a < c  by {reason}")


class ReasonTests(unittest.TestCase):
    def test_search_transitivity_and_source(self):
        result = inspect_step(direct("?join"), "strict_bound", "?join", search=True)
        (hit,) = result["candidates"]
        self.assertEqual(hit["reference"], "lt_of_le_of_lt hab hbc")
        self.assertEqual(hit["origin"], "Mathlib.Order.Defs.PartialOrder")
        self.assertEqual(hit["bindings"], {"a": "a", "b": "b", "c": "c"})
        self.assertEqual(hit["evidence"], ["hab", "hbc"])
        self.assertEqual(hit["remaining"], [])
        self.assertFalse(hit["verified"])
        self.assertEqual(local(direct(hit["reference"]))["diagnostics"], [])

    def test_partial_rule_application(self):
        goal = Relation("x", "<", "z")
        results = candidates(goal, ["x", "y", "z"], {"h": Relation("x", "≤", "y")}, {})
        hit = next(r for r in results if r["reference"] == "lt_of_le_of_lt h ?p2")
        self.assertEqual(hit["remaining"], ["y < z"])
        self.assertEqual(hit["evidence"], ["h"])
        self.assertFalse(hit["verified"])

    def test_find_renamed_lemma_and_infer_intermediate_variable(self):
        text = (
            BOUND
            + """theorem renamed
  let x, y, z ∈ ℝ
  assume hp : x ≤ y
  assume hq : y < z
  show x < z
proof
  calc
    x < z  by ?join
end
"""
        )
        hits = inspect_step(text, "renamed", "s1", search=True)["candidates"]
        hit = next(h for h in hits if h["origin"] == "previous declaration")
        self.assertEqual(hit["reference"], "strict_bound x y z hp hq")
        self.assertEqual(hit["bindings"], {"a": "x", "b": "y", "c": "z"})
        self.assertEqual(local(text.replace("?join", hit["reference"]))["diagnostics"], [])

    def test_incomplete_lemma_is_not_a_candidate(self):
        text = HELPER.replace("by h", "by ?missing") + BOUND
        hits = inspect_step(text, "strict_bound", "s1", search=True)["candidates"]
        self.assertEqual([h["reference"] for h in hits], ["hab"])

    def test_transitivity_requires_matching_intermediate_endpoint_and_order(self):
        for reason in ("lt_trans hab hbc", "lt_of_le_of_lt hbc hab", "lt_of_le_of_lt hab"):
            with self.subTest(reason=reason):
                self.assertEqual(
                    local(direct(reason))["diagnostics"][0]["code"], "proof.unknown_reason"
                )
        hypotheses = {"h": Relation("a", "<", "b"), "k": Relation("c", "<", "d")}
        self.assertIsNone(resolve("lt_trans h k", list("abcd"), hypotheses, {}))

    def test_helper_literals_and_suffixes(self):
        helper = parse(HELPER.replace("x ≤ y", "x + 1 ≤ 1").replace("x, y", "x"))[0].claim
        for rhs in ("1", "0"):
            goal = Relation("x + 1", "≤", rhs)
            hits = candidates(goal, ["x"], {"h": goal}, {"helper": helper})
            self.assertEqual(any(h["reference"] == "helper x h" for h in hits), rhs == "1")

    def test_equality_does_not_imply_strictness(self):
        text = (
            BOUND.replace("a ≤ b", "a = b").replace("b < c", "b = c").replace("< c  by", "= c  by")
        )
        (diagnostic,) = local(text)["diagnostics"]
        self.assertEqual(diagnostic["code"], "proof.conclusion_mismatch")
        self.assertEqual(diagnostic["actual"], "a = c")
        self.assertEqual(local(text.replace("show a < c", "show a = c"))["diagnostics"], [])

    def test_rfl_requires_identical_endpoints(self):
        self.assertIsNone(resolve("rfl", ["a", "b"], {}, {}, goal=Relation("a", "=", "b")))
        self.assertIsNone(resolve("rfl", ["a"], {}, {}, goal=Relation("a", "<", "a")))
        rel = Relation("x + 1", "=", "x + 1")
        self.assertEqual(resolve("rfl", ["x"], {}, {}, goal=rel), rel)
