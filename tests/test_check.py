import unittest
from unittest.mock import patch

from lath.check import analyze
from lath.syntax import parse
from lath.verify import read_axioms, verify
from tests.test_syntax import EXAMPLES

BOUND = (EXAMPLES / "strict_bound.lath").read_text()
LARGER = (EXAMPLES / "larger.lath").read_text()
MISTAKE = BOUND.replace("a ≤ b  by", "a < b  by")
HELPER = """theorem helper
  let x, y ∈ ℝ
  assume h : x ≤ y
  show x ≤ y
proof
  calc
    x ≤ y  by h
end

"""
DEPENDENT = HELPER + BOUND.replace("by hab", "by helper a b hab")


def local(source):
    return analyze(parse(source), source)


class ProofTests(unittest.TestCase):
    def test_reason_mismatch(self):
        report = verify(MISTAKE)
        self.assertFalse(report["verified"])
        self.assertEqual(report["lean"]["status"], "not_run")
        (error,) = report["diagnostics"]
        self.assertEqual(error["code"], "proof.reason_type_mismatch")
        self.assertEqual(error["step"], "s1")
        self.assertEqual(error["source"]["line"], 8)
        self.assertEqual(error["expected"], "a < b")
        self.assertEqual(error["actual"], {"reference": "hab", "type": "a ≤ b"})
        self.assertEqual(
            error["suggestion"], {"replaceStepWith": "a ≤ b  by hab", "verified": False}
        )

    def test_weaker_premise(self):
        # a = b = c = 0 satisfies both premises and falsifies the conclusion.
        text = BOUND.replace("b < c", "b ≤ c").replace("< c  by hbc", "≤ c  by hbc")
        report = verify(text)
        self.assertFalse(report["verified"])
        (error,) = report["diagnostics"]
        self.assertEqual(error["code"], "proof.conclusion_mismatch")
        self.assertEqual(error["actual"], "a ≤ c")

    def test_variable_scope_and_order(self):
        larger = local(LARGER)
        self.assertEqual(larger["diagnostics"], [])
        (step,) = larger["declarations"][0]["steps"]
        self.assertEqual(step["witnesses"], {"y": "x + 1"})
        swapped = LARGER.replace("∀ x : ℝ, ∃ y", "∃ y : ℝ, ∀ x").replace(
            "take x\n  choose x + 1", "choose x + 1\n  take x"
        )
        report = verify(swapped, against=LARGER)
        self.assertFalse(report["verified"])
        self.assertFalse(report["statementPreserved"])
        self.assertEqual(report["diagnostics"][0]["code"], "scope.witness")

    def test_unsafe_or_unsupported_steps(self):
        for text, code in [
            (BOUND.replace("hab :", "hbc :"), "scope.duplicate"),
            (BOUND.replace("show a", "show d"), "scope.unbound"),
            (BOUND.replace("by hab", "by missing"), "proof.unknown_reason"),
            (BOUND.replace("< c  by", "a < c  by"), "proof.disconnected"),
            (BOUND.replace("show a < c", "show 0 < 1"), "type.ambiguous"),
            (DEPENDENT.replace("helper a b hab", "helper b a hab"), "proof.unknown_reason"),
            (LARGER.replace("choose x + 1", "choose x"), "proof.conclusion_mismatch"),
            (LARGER.replace("take x", "take y"), "proof.quantifier"),
            (LARGER.replace("  take x\n", ""), "proof.quantifier_count"),
        ]:
            with self.subTest(code=code):
                self.assertIn(code, [d["code"] for d in local(text)["diagnostics"]])

    def test_holes_in_dependencies(self):
        self.assertEqual(local(DEPENDENT)["diagnostics"], [])
        for hole in ("?missing", "sorry", "admit"):
            with self.subTest(hole=hole):
                report = verify(DEPENDENT.replace("by h\n", f"by {hole}\n"))
                self.assertFalse(report["verified"])
                (obligation,) = report["obligations"]
                self.assertEqual(obligation["goal"], "x ≤ y")
                self.assertEqual(obligation["assumptions"], {"h": "x ≤ y"})
                self.assertEqual(report["diagnostics"][-1]["code"], "proof.incomplete_dependency")

    @patch("lath.verify.subprocess.run", side_effect=FileNotFoundError("lake"))
    def test_no_verifier(self, _):
        report = verify(BOUND)
        self.assertEqual(report["lean"]["status"], "unavailable")
        self.assertFalse(report["verified"])

    def test_axiom_report(self):
        self.assertEqual(read_axioms("'foo' does not depend on any axioms", "foo"), [])
        self.assertIsNone(read_axioms("'foo' depends on axioms: [sorryAx]", "other"))
        self.assertEqual(read_axioms("'foo' depends on axioms: [a,\n b]", "foo"), ["a", "b"])

    @patch("lath.verify.subprocess.run")
    def test_incomplete_or_untrusted_audit(self, run):
        run.return_value.returncode = 0
        run.return_value.stderr = ""
        for output in [
            "",
            "'strict_bound' depends on axioms: [sorryAx]",
            "'strict_bound' depends on axioms: [undocumented]",
        ]:
            with self.subTest(output=output):
                run.return_value.stdout = output
                self.assertFalse(verify(BOUND)["verified"])

    def test_source_locations(self):
        for wrong, line in [
            (BOUND.replace("show a", "show d"), 5),
            (BOUND.replace("hab : a", "hab : d"), 3),
        ]:
            self.assertEqual(local(wrong)["diagnostics"][0]["source"]["line"], line)
        location = local(MISTAKE)["diagnostics"][0]["source"]
        self.assertEqual(location["reasonColumn"], 15)

    def test_claim_difference_is_reported_even_if_the_proof_is_incomplete(self):
        changed = MISTAKE.replace("hab : a ≤ b", "hab : a < b").replace("by hab", "by ?later")
        report = verify(changed, against=BOUND)
        error = report["diagnostics"][-1]
        self.assertEqual(error["code"], "claim.changed")
        self.assertIn("(hab : a ≤ b)", error["expected"])
        self.assertIn("(hab : a < b)", error["actual"])
