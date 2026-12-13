"""A mathematical method constrains the final inference of a proof."""

import unittest

from lath.chains import TRANSITIVE
from lath.inference import search
from lath.model import Claim, Relation


def relation(text):
    for op in ("=", "<", "≤"):
        left, sep, right = text.partition(f" {op} ")
        if sep:
            return Relation(left, op, right)
    raise ValueError(text)


def find(goal, rules=None, facts=(), *, domain="ℝ", earlier=None, **options):
    return search(
        relation(goal),
        domain,
        list("abcdefxyz"),
        {f"h{i}": relation(text) for i, text in enumerate(facts)},
        earlier or {},
        rules=frozenset(rules) if rules is not None else None,
        **options,
    )


class FilteredSearchTests(unittest.TestCase):
    def proof(self, goal, rules, facts, term, **options):
        result = find(goal, rules, facts, **options)
        self.assertEqual(result["status"], "found", result)
        self.assertEqual(result["term"], term)
        self.assertEqual(result["inferences"][-1]["goal"], goal)
        self.assertTrue(all(not c["verified"] for c in result["candidates"]))
        replay = find(goal, None, facts, requested=term, limit=4096, **options)
        self.assertEqual(replay["term"], term)
        return result

    def test_reflexivity_and_symmetry_need_their_own_evidence(self):
        rules = {"rfl", "le_refl"}
        self.proof("a = a", rules, ["a = a"], "rfl")
        self.proof("a ≤ a", rules, ["a ≤ a"], "le_refl a")
        self.assertEqual(find("a < a", rules, ["a < a"])["status"], "unresolved")
        self.proof("a = b", {"Eq.symm"}, ["a = b", "b = a"], "Eq.symm h1")
        self.proof("a = a + 0", {"Eq.symm"}, [], "Eq.symm (add_zero a)")
        partial = find("a = b", {"Eq.symm"}, ["a = b"])
        self.assertIsNone(partial["term"])
        self.assertEqual(partial["candidates"][0]["remaining"], ["b = a"])

    def test_assumptions_and_earlier_theorems_are_not_named_methods(self):
        goal = "a < b"
        prior = Claim("prior", ("a", "b"), (), (), relation(goal), 1, (), 2)
        for rules in (set(), {"prior", "h0"}, {"lt_add_one"}, {"rfl"}):
            result = find(goal, rules, [goal], earlier={"prior": prior})
            self.assertEqual(result["status"], "unresolved")
            self.assertEqual(result["candidates"], [])
        self.assertEqual(find(goal, facts=[goal])["term"], "h0")

    def test_composition_passes_over_shorter_unrelated_proofs(self):
        facts = ["a < d", "a ≤ b", "b < c", "c ≤ d"]
        self.proof("a < d", {"lt_of_le_of_lt"}, facts, "lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)")
        self.proof("a < d", {"lt_of_lt_of_le"}, facts, "lt_of_lt_of_le (lt_of_le_of_lt h1 h2) h3")
        self.proof(
            "a < e",
            {"lt_trans"},
            ["a < e", "a ≤ b", "b < c", "c < d", "d ≤ e"],
            "lt_trans (lt_of_le_of_lt h1 h2) (lt_of_lt_of_le h3 h4)",
        )
        self.proof(
            "a = d",
            TRANSITIVE,
            ["a = d", "b = a", "b = c", "c = d"],
            "Eq.trans (Eq.trans (Eq.symm h1) h2) h3",
        )
        self.proof(
            "a ≤ d",
            TRANSITIVE,
            ["a ≤ d", "a ≤ b", "b ≤ c", "c ≤ d"],
            "le_trans (le_trans h1 h2) h3",
        )
        self.assertEqual(find("a = b", TRANSITIVE, ["a = b"])["status"], "unresolved")

    def test_transitivity_cannot_hide_weakening_or_strengthen_the_result(self):
        facts = ["a ≤ b", "b < c", "c ≤ d"]
        self.assertIsNone(find("a ≤ d", TRANSITIVE, facts)["term"])
        self.assertIsNone(find("a < d", {"lt_trans"}, facts)["term"])
        self.assertIsNone(find("a < c", TRANSITIVE, ["a ≤ b", "b ≤ c"])["term"])
        self.proof(
            "a ≤ d", {"le_of_lt"}, facts, "le_of_lt (lt_of_lt_of_le (lt_of_le_of_lt h0 h1) h2)"
        )
        self.proof("a ≤ a + 1", {"le_of_lt"}, [], "le_of_lt (lt_add_one a)")
        self.assertIsNone(find("a ≤ b", {"le_of_lt"}, ["a ≤ b"])["term"])
        partial = find("a ≤ c", TRANSITIVE, ["a ≤ c", "a ≤ b"])
        self.assertTrue(any(c["remaining"] == ["b ≤ c"] for c in partial["candidates"]))
        self.assertTrue(all(c["reference"].startswith("le_trans ") for c in partial["candidates"]))

    def test_congruence_checks_both_arguments_of_the_same_operation(self):
        self.proof(
            "a + c = b + d",
            {"congr"},
            ["a + c = b + d", "a = b", "d = c"],
            "congr (congrArg Add.add h1) (Eq.symm h2)",
        )
        self.proof(
            "(a + 0) * c = a * c", {"congr"}, [], "congr (congrArg Mul.mul (add_zero a)) rfl"
        )
        self.proof("a ^ 2 = b ^ 2", {"congr"}, ["a = b"], "congr (congrArg HPow.hPow h0) rfl")
        self.assertIsNone(find("a + b = a * b", {"congr"}, ["a + b = a * b"])["term"])
        self.assertIsNone(find("a + b = b + a", {"congr"})["term"])
        partial = find("a + c = b + d", {"congr"}, ["c = d"])
        self.assertIsNone(partial["term"])
        self.assertEqual(partial["candidates"][0]["remaining"], ["a = b"])
        self.assertEqual(partial["candidates"][0]["evidence"], ["h0"])

    def test_normalization_is_distinct_from_its_last_lean_operation(self):
        goal = "a + 0 + 0 = a"
        normalized = find(goal, {"normalization"}, [goal])
        self.assertTrue(normalized["term"].startswith("Eq.trans "))
        self.assertEqual(normalized["candidates"][0]["origin"], "normalization")
        self.assertIsNone(find(goal, TRANSITIVE)["term"])
        self.assertIsNone(find(goal, {"add_zero"})["term"])
        self.assertIsNone(find("a = b", {"normalization"}, ["a = b"])["term"])
        self.assertIsNone(find("a = b", {"normalization"}, ["b = a"])["term"])

    def test_subgoals_are_automatic_but_replay_and_budgets_are_exact(self):
        goal, rules = "x < x + 1", {"lt_add_of_pos_right"}
        self.assertEqual(find(goal)["term"], "lt_add_one x")
        result = self.proof(goal, rules, [], "lt_add_of_pos_right x zero_lt_one")
        self.assertIsNone(find(goal, rules, requested="lt_add_one x")["term"])
        self.assertIsNone(find(goal, rules, requested="lt_add_of_pos_right y zero_lt_one")["term"])
        self.assertIsNone(find(goal, rules, premise=relation("1 < 0"))["term"])
        self.assertEqual(find(goal, rules, limit=result["work"])["term"], result["term"])
        for limit in [0, result["work"] - 1]:
            limited = find(goal, rules, limit=limit)
            self.assertEqual(limited["status"], "budget_exhausted")
            self.assertEqual(limited["work"], limit)
            self.assertIsNone(limited["term"])
        self.proof("0 ≤ a", {"Nat.zero_le"}, ["0 ≤ a"], "Nat.zero_le _", domain="ℕ")
