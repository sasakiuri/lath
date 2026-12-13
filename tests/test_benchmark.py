"""Synthetic counters exercise the replay protocol without requiring Lean."""

import unittest
from unittest.mock import patch

from benchmarks import evaluate, references, score


def draft(text, tokens=12, seconds=2):
    return {"source": text, "tokens": tokens, "seconds": seconds}


class BenchmarkTests(unittest.TestCase):
    def setUp(self):
        self.tasks = references()
        self.run_data = {
            "model": "fixture",
            "tokenizer": "fixture",
            "tokenBudget": 30,
            "timeBudgetSeconds": 5,
            "answers": {"lath": {}, "lean": {}},
        }
        self.runner = self.enterContext(patch("lath.verify._run_lean"))
        self.runner.return_value = {"status": "accepted", "axioms": {}, "unapproved": {}}

    def test_paired_denominators_and_missing_answers(self):
        for language in ("lath", "lean"):
            answers = self.run_data["answers"][language]
            for name in ("strict_bound", "larger", "two_steps"):
                answers[name] = [draft(self.tasks[name][language])]
            answers["larger"].insert(0, draft("incomplete"))
        result = evaluate(self.run_data)
        for language in ("lath", "lean"):
            practice = result[language]["practice"]
            self.assertEqual(practice["firstPass"], [1, 2])
            self.assertEqual(practice["repairs"], [1, 1])
            self.assertEqual(practice["solved"], [2, 2])
            self.assertEqual(practice["tokens"], 36)
            self.assertEqual(practice["checks"], 3)
            self.assertEqual(practice["leanChecks"], 2)
            held_out = result[language]["heldOut"]
            self.assertEqual(held_out["solved"], [1, 2])
            self.assertEqual(held_out["repairs"], [0, 1])
            self.assertEqual(held_out["tasks"]["sandwich"]["attempts"], [])

    def test_modified_claim_and_hole_are_failures(self):
        for language in ("lath", "lean"):
            original = self.tasks["strict_bound"][language]
            changed = original.replace("a ≤ b", "a < b")
            unfinished = original.replace("by hab", "by ?todo").replace(":= hab", ":= ?todo")
            row = score(
                [draft(changed), draft(unfinished)], original, language == "lean", self.run_data
            )
            self.assertFalse(row["solved"])
            first, second = row["attempts"]
            self.assertIn("claim.changed", first["diagnostics"])
            self.assertIn("proof.hole", second["diagnostics"])

    def test_cumulative_budgets(self):
        original = self.tasks["larger"]["lath"]
        for attempt in (draft(original, tokens=19), draft(original, seconds=4)):
            row = score([draft("incomplete"), attempt], original, False, self.run_data)
            self.assertFalse(row["solved"])
            self.assertEqual(row["attempts"][-1]["status"], "over_budget")
            self.assertEqual(row["checks"], 1)
        self.runner.assert_not_called()

    def test_infrastructure_failure_invalidates_run(self):
        self.runner.return_value = {"status": "unavailable"}
        with self.assertRaises(ValueError):
            evaluate(self.run_data)

    def test_invalid_metadata(self):
        for value in (False, 0, -1, float("inf"), float("nan")):
            with self.subTest(value=value), self.assertRaises(ValueError):
                evaluate({**self.run_data, "timeBudgetSeconds": value})
        with self.assertRaises(ValueError):
            evaluate({**self.run_data, "answers": {"lean": {}}})
