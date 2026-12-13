"""Exercise metric accounting without calling Lean or asserting machine timings."""

import hashlib
import unittest
from unittest.mock import patch

from benchmarks.completion import (
    EXAMPLE_NAMES,
    imported_names,
    mask,
    negative_controls,
    probe,
    run,
    sources,
)
from lath.syntax import parse, render


class CompletionMetricsTests(unittest.TestCase):
    def test_frozen_examples_match_8c54210(self):
        corpus = "".join(sources()[: len(EXAMPLE_NAMES)]).encode()
        self.assertEqual(
            hashlib.sha256(corpus).hexdigest(),
            "541da267ffaf17332d1c1a7880a143ae6cc067fb975d90f1edb980078551952a",
        )

    def test_imported_names_require_exact_reconstruction(self):
        explicit = sources()[-1].replace("  show a < c", "  assume direct : a < c\n  show a < c")
        code = render(parse(explicit), lean=True)
        with patch("benchmarks.completion.naturalize", return_value=parse(mask(explicit, "auto"))):
            # Completion prefers the new local assumption over the original lt_trans proof.
            self.assertEqual(imported_names(code)["hiddenLemmaUses"], [0, 1])

    def test_imported_names_cover_the_whole_explicit_batch(self):
        code = render(parse("\n".join(sources())), lean=True)
        self.assertEqual(imported_names(code)["hiddenLemmaUses"], [9, 9])

    def test_corpus(self):
        batch = parse("\n".join(sources()))
        self.assertEqual(len(batch), 10)
        self.assertEqual(len({t.claim.name for t in batch}), 10)
        self.assertEqual(sum(len(t.steps) for t in batch), 16)
        self.assertEqual([d.name for d in batch.definitions], ["bump"])

    def test_mask_keeps_branches_and_comments(self):
        text = sources()[3].replace("by hlt", "by hlt  -- by hlt")
        auto = mask(text, "auto")
        self.assertEqual(auto.count("by auto"), 4)
        self.assertIn("by auto  -- by hlt", auto)
        self.assertEqual(parse(text)[0].split, parse(auto)[0].split)
        self.assertEqual(mask(text, "?test", 10), text.replace("by hlt  --", "by ?test  --"))

    def test_local_facts_and_lemma_names_are_distinct(self):
        for text, facts, lemmas, rfl in [
            (sources()[0], 0, 1, 1),
            (sources()[2], 2, 0, 0),
            (sources()[4], 0, 2, 0),
        ]:
            row = probe(text, mask(text, "auto"))
            self.assertEqual(row["explicit"]["localFactUses"], facts)
            self.assertEqual(row["explicit"]["namedLemmaUses"], lemmas)
            self.assertEqual(row["explicit"]["reflexivityUses"], rfl)
            self.assertEqual(row["automatic"]["namedLemmaUses"], 0)
            self.assertEqual(row["automatic"]["autoUses"], row["steps"])
            self.assertEqual(row["automatic"]["reasonCharacters"], 4 * row["steps"])
            self.assertEqual(row["sameGoalAndBranch"], row["steps"])
            self.assertEqual(row["isolatedEdits"], row["steps"])

    @patch("lath.verify._run_lean")
    def test_negative_controls_require_open_obligations(self, lean):
        controls = negative_controls()
        lean.assert_not_called()
        self.assertEqual(controls["rejectedAsExpected"], [4, 4])
        for case in controls["cases"].values():
            self.assertFalse(case["verified"])
        self.assertEqual(controls["cases"]["zeroBudget"]["diagnostics"], ["proof.search_limit"])

    @patch("lath.verify._run_lean")
    def test_verify_both_roundtrips(self, lean):
        lean.return_value = {
            "status": "accepted",
            "axioms": {"larger": ["propext"]},
            "unapproved": {"larger": []},
            "expansions": {"larger": "verbose proof"},
        }
        report = run([sources()[1]])
        self.assertTrue(report["verified"])
        for key in ("explicitRoundtrip", "leanRoundtrip", "roundtrip"):
            self.assertEqual(report[key]["theoremProofsPreserved"], [1, 1])
        self.assertEqual(report["leanRoundtrip"]["hiddenLemmaUses"], [1, 1])
        self.assertNotIn("expansions", report["automaticLean"])
        self.assertEqual(report["axiomDelta"]["larger"], {"added": [], "removed": []})

    @patch("lath.verify._run_lean")
    def test_passing_proofs_with_changed_axioms_fail_the_comparison(self, lean):
        def accepted(code, doc):
            axioms = ["propext"] if doc[0].steps[0].reason == "auto" else []
            return {"status": "accepted", "axioms": {"strict_bound": axioms}, "unapproved": {}}

        lean.side_effect = accepted
        report = run([sources()[2]])
        self.assertEqual(report["localRates"]["exactReasonInCompleteHits"], [2, 2])
        self.assertEqual(report["axiomDelta"]["strict_bound"]["added"], ["propext"])
        self.assertFalse(report["axiomsPreserved"])
        self.assertFalse(report["verified"])
