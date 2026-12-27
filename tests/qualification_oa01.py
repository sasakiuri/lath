"""OA01. Unrestricted real maximum with two proof branches."""

from pathlib import Path
import tempfile
import unittest

from tests.formal_scalars import ROOT, ScalarChecks, command


class HalfEnvelope(ScalarChecks, unittest.TestCase):
    example = "HalfEnvelope"
    name = "OAI.ExactModuli.half_envelope"
    signature = "∀ (t : ℝ), (t + max 0 (t - 2)) / 2 = max (t / 2) (t - 1)"

    def test_checked_cases(self):
        r, reference, result = self.check_roundtrip()
        self.assertIn("add_max", reference["dependencies"])
        self.assertIn("max_div_div_right", reference["dependencies"])
        self.assertNotIn("add_max", result["dependencies"])
        for name in ("le_total", "Or.elim", "max_eq_left", "max_eq_right",
                     "sub_nonpos", "sub_nonneg", "HSub.hSub", "HDiv.hDiv", "Max.max"):
            self.assertIn(name, result["dependencies"])
        decisions = r["reading"]["decisions"]
        self.assertEqual(len(decisions), 30)
        for rule, source in (("nonpositive difference", "below"), ("nonnegative difference", "above")):
            [decision] = [d for d in decisions if d["candidate"] == f"{rule} {source}"]
            self.assertEqual([p["sourceName"] for p in decision["locals"]], [source])
        samples = ROOT / "tests/formal/EnvelopeSamples.lean"
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Samples.lean"
            path.write_text(r["original"]["emission"]["code"] + "\n" +
                            samples.read_text(encoding="utf-8"), encoding="utf-8")
            command(["lake", "env", "lean", "-DwarningAsError=true", path])

    def test_extra_positivity(self):
        self.check_change("  show", "  assume positive : 0 < t\n  show")

    def test_missing_branch_and_denominator(self):
        self.check_mutations([
            (self.source[self.source.index("  case right"):], "end\n", "syntax.invalid"),
            ("show (t + max(0, t - 2)) / 2 = max(t / 2, t - 1)",
             "show (t + max(0, t - 2)) / 2 = t - 1", "proof.chain_goal"),
            (" / 2 = max(t / 2, t - 1)", " / 3 = max(t / 2, t - 1)", "proof.chain_goal"),
            (" / 2", " / 3", "proof.scalar"),
            ("left maximum sign", "right maximum sign", "proof.scalar"),
            ("substitution twice", "substitution unit", "proof.scalar"),
            ("halving both sides sums", "halving both sides sign", "proof.scalar"),
        ])
