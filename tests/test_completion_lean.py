"""Run python3 -m tests.test_completion_lean --lean for live endpoint checks."""

import sys
import unittest
from unittest.mock import patch

from lath.syntax import parse, render
from lath.verify import audit_step, roundtrip, verify
from tests.test_check import BOUND, LARGER

SINGLE = BOUND.split("  calculation")[0] + "  clearly a < c\nend\n"
BATCH = SINGLE + "\n" + LARGER.replace("by adding one", "by automatic reasoning")


class CompletionAuditTests(unittest.TestCase):
    @patch("lath.verify._run_lean")
    def test_unresolved_auto_stays_unverified(self, run):
        for source, budget in [(SINGLE, 0), (SINGLE.replace("b < c", "b ≤ c"), 512)]:
            with self.subTest(source=source, budget=budget):
                trip = roundtrip(source, budget=budget)
                self.assertFalse(trip["verified"])
                self.assertFalse(trip["proofPreserved"])
                self.assertIsNone(trip["axiomsPreserved"])
                self.assertEqual(trip["before"]["lean"]["status"], "not_run")
                self.assertNotIn("generatedLean", trip["before"])
        run.assert_not_called()

    @patch("lath.verify._run_lean")
    def test_alternative_proof_cannot_replace_the_selected_term(self, run):
        # Same statement, different proof. The renderer has to preserve both.
        with patch("lath.verify.render", return_value=render(parse(BOUND), lean=True)):
            report = verify(SINGLE)
        self.assertEqual(report["lean"]["status"], "conversion_mismatch")
        self.assertFalse(report["verified"])
        run.assert_not_called()

    @patch("lath.verify.subprocess.run")
    def test_missing_expansion_fails_audit(self, run):
        run.return_value.returncode = 0
        run.return_value.stderr = ""
        run.return_value.stdout = "'strict_bound' does not depend on any axioms\n"
        report = verify(SINGLE)
        self.assertEqual(report["lean"]["status"], "audit_failed")
        self.assertFalse(report["verified"])
        self.assertIn("#print strict_bound", run.call_args.kwargs["input"])

    @patch("lath.verify.subprocess.run")
    def test_explicit_request_reuses_automatic_expansion(self, run):
        run.return_value.returncode = 0
        run.return_value.stderr = ""
        run.return_value.stdout = (
            "'strict_bound' does not depend on any axioms\n"
            "theorem strict_bound : mock_type := mock_proof\n"
        )
        report = verify(SINGLE, expand="strict_bound")
        self.assertEqual(run.call_args.kwargs["input"].count("#print strict_bound"), 1)
        lean = report["lean"]
        self.assertEqual(lean["expanded"], lean["expansions"]["strict_bound"])


def lean_replay():
    """Check both conversion directions and a still-incomplete draft with real Lean."""
    forward = roundtrip(BATCH)
    if not forward["verified"]:
        raise AssertionError(forward)
    first = forward["before"]
    code = first["generatedLean"]
    if "lt_of_le_of_lt hab hbc" not in code or ":= auto" in code:
        raise AssertionError(code)
    expansions = first["lean"]["expansions"]
    if set(expansions) != {"strict_bound", "larger"}:
        raise AssertionError(expansions)
    if (
        "@lt_of_le_of_lt" not in expansions["strict_bound"]
        or "theorem larger" in expansions["strict_bound"]
    ):
        raise AssertionError(expansions)
    if "@Exists.intro" not in expansions["larger"]:
        raise AssertionError(expansions)
    reverse = roundtrip(code, lean=True)
    if not reverse["verified"] or not reverse["textPreserved"]:
        raise AssertionError(reverse)
    if reverse["after"]["lean"]["axioms"] != first["lean"]["axioms"]:
        raise AssertionError(reverse)
    source = LARGER.replace("by adding one", "by automatic reasoning") + BOUND.replace(
        "by hab", "by ?later"
    ).replace("by hbc", "by auto")
    draft = verify(source)
    audit = audit_step(source, draft, 1, 1)
    if draft["verified"] or not audit["verified"] or audit["lean"]["status"] != "accepted":
        raise AssertionError((draft, audit))
    if set(audit["lean"]["expansions"]) != set(expansions):
        raise AssertionError(audit)
    print("Lean checked both round trips, both expansions and the isolated draft step.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        lean_replay()
    else:
        unittest.main()
