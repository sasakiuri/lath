"""Adversarial input controls only. Never sign or approve an S04 packet."""

import unittest
from unittest.mock import patch

from tools.fixture_intake import check_pair, required, verify


class FixtureIntakeTests(unittest.TestCase):
    def test_coverage_and_missing_authorization(self):
        scope = required()
        self.assertEqual(sum(x.startswith("signature/") for x in scope), 51)
        self.assertEqual(sum(x.startswith("method/") for x in scope), 42)
        self.assertTrue({"induction", "boundedUniversal", "obtain", "function"} <= scope)
        with patch.dict("os.environ", {"LATH_S04_TRUST_SHA256": ""}):
            with self.assertRaisesRegex(ValueError, "trust pin"):
                verify()

    def test_reject_incomplete_or_unchanged_inputs(self):
        row = dict(id="invalid", covers=["constant"], source="define n : ℕ = 0",
                   mutation="define n : ℕ = 1", difference="body",
                   lean="inert text", targets=[])
        for fields, error in [
            ({"mutation": row["source"]}, "unchanged"),
            ({"mutation": "define"}, "Expected document"),
            ({"covers": ["invented"]}, "judgment"),
            ({"covers": []}, "judgment"),
            ({"lean": ""}, "Missing lean"),
            ({}, "typed targets"),
            ({"targets": [{"name": "n"}]}, "fields"),
        ]:
            with self.subTest(fields=fields), self.assertRaisesRegex(ValueError, error):
                check_pair({**row, **fields})

    def test_layout_cannot_supply_a_mutation(self):
        # Inert text isolates the grammar check. No Lean or review is supplied.
        row = dict(id="layout", covers=["constant"], source="define n : ℕ = 0",
                   difference="body", lean="inert text", targets=[
                       dict(name="n", kind="definition", signature="inert", body="text",
                            structures=[], dependencies=[]),
                   ])
        for mutation in (
            "define n : ℕ = 0 -- same value",
            "\tdefine n : ℕ = 0\r\n",
            "\n-- heading\ndefine n : ℕ = 0\n",
            "define n:ℕ=0",
        ):
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "unchanged"):
                check_pair(dict(row, mutation=mutation))
        check_pair(dict(row, mutation="\tdefine n : ℕ = 1 -- changed value\r\n"))
