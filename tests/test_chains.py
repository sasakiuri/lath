import unittest
from unittest.mock import Mock

from lath.chains import prove_chain
from lath.model import Relation


class ChainTests(unittest.TestCase):
    def test_mixed_order_and_reversed_equality(self):
        goal = Relation("a", "<", "d")
        facts = {
            "hba": Relation("b", "=", "a"),
            "hbc": Relation("b", "≤", "c"),
            "hcd": Relation("c", "<", "d"),
        }
        term, trace = prove_chain(goal, facts, lambda: None, 3)
        self.assertEqual(
            term, "lt_of_le_of_lt (le_trans (le_of_eq (Eq.symm hba)) hbc) hcd"
        )
        self.assertEqual(
            [s["rule"] for s in trace],
            ["Eq.symm", "le_of_eq", "le_trans", "lt_of_le_of_lt"],
        )
        self.assertEqual(trace[0]["premises"], ["b = a"])
        self.assertEqual(trace[-1]["goal"], str(goal))
        self.assertEqual(trace[-1]["evidence"], [trace[-2]["term"], "hcd"])
        self.assertEqual(trace[-1]["premises"], ["a ≤ c", "c < d"])
        self.assertTrue(all(s["meaning"] for s in trace))
        self.assertIsNone(prove_chain(goal, facts, lambda: None, 2))

    def test_only_equalities_can_be_reversed(self):
        facts = {
            "hab": Relation("a", "=", "b"),
            "hcb": Relation("c", "=", "b"),
            "hcd": Relation("c", "≤", "d"),
        }
        term, trace = prove_chain(Relation("a", "=", "c"), facts, lambda: None, 2)
        self.assertEqual(term, "Eq.trans hab (Eq.symm hcb)")
        self.assertEqual(trace[-1]["term"], term)
        for goal in (
            Relation("a", "=", "d"),
            Relation("a", "<", "d"),
            Relation("d", "≤", "a"),
        ):
            self.assertIsNone(prove_chain(goal, facts, lambda: None, 100))

    def test_strict_path_survives_shorter_weak_path(self):
        facts = {
            "hac": Relation("a", "≤", "c"),
            "hab": Relation("a", "<", "b"),
            "hbc": Relation("b", "<", "c"),
            "hcd": Relation("c", "≤", "d"),
        }
        term, _ = prove_chain(Relation("a", "<", "d"), facts, lambda: None, 3)
        self.assertEqual(term, "lt_of_lt_of_le (lt_trans hab hbc) hcd")
        term, _ = prove_chain(Relation("a", "≤", "d"), facts, lambda: None, 3)
        self.assertEqual(term, "le_trans hac hcd")

    def test_shortest_path_in_assumption_order(self):
        facts = {
            "first": Relation("k + 1", "<", "y"),
            "second": Relation("k + 1", "<", "z"),
            "hz": Relation("z", "<", "m"),
            "hy": Relation("y", "<", "m"),
        }
        goal = Relation("k + 1", "≤", "m")
        term, _ = prove_chain(goal, facts, lambda: None, 10)
        self.assertEqual(term, "le_of_lt (lt_trans first hy)")
        facts["direct"] = goal
        term, _ = prove_chain(goal, facts, lambda: None, 10)
        self.assertEqual(term, "direct")

    def test_attempts_are_bounded_and_budget_exhaustion_propagates(self):
        goal = Relation("a", "<", "c")
        facts = {"hab": Relation("a", "<", "b"), "hbc": Relation("b", "≤", "c")}
        spend = Mock(side_effect=[None, TimeoutError])
        self.assertIsNone(prove_chain(goal, facts, spend, 0))
        spend.assert_not_called()
        with self.assertRaises(TimeoutError):
            prove_chain(goal, facts, spend, 2)
        self.assertEqual(spend.call_count, 2)
        spend = Mock()
        self.assertIsNone(prove_chain(goal, facts, spend, 1))
        spend.assert_called_once_with()

    def test_no_free_form_evidence(self):
        goal = Relation("x", "≤", "z")
        for name in ("sorry", "admit", "h; exact h", "by trivial"):
            self.assertIsNone(prove_chain(goal, {name: goal}, lambda: None, 2))
