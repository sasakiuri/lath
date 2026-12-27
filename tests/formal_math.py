"""Local controls for OpenAI and Anthropic proofs, separate from upstream reproduction."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests.qualification_oa01 import HalfEnvelope
from tests.qualification_rp01 import SquareBound

__all__ = ["FormalMathExamples", "HalfEnvelope", "SquareBound"]

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "docs/milestones"


class FormalMathExamples(unittest.TestCase):
    def verify(self, manuscript, expected_exit):
        proc = subprocess.run(
            ["target/release/lath-preview", "verify", manuscript, "--against",
             EXAMPLES / manuscript.with_suffix(".lean").name, "--json"],
            cwd=ROOT, capture_output=True, timeout=180,
        )
        self.assertEqual(proc.returncode, expected_exit, (proc.stderr, proc.stdout[:500]))
        report = json.loads(proc.stdout)
        self.assertEqual(report["exitCode"], expected_exit)
        return report

    def check_proof(self, name, theorem):
        result = self.verify(EXAMPLES / name, 0)["result"]
        self.assertIs(result["statementPreserved"], True)
        self.assertIs(result["verified"], True)
        self.assertIs(result["audit"]["audited"], True)
        self.assertEqual(result["obligations"], [])
        self.assertEqual(result["lean"]["axioms"], {theorem: []})

    def check_rejection(self, name, original, replacement, diagnostic):
        source = (EXAMPLES / name).read_text(encoding="utf-8")
        self.assertEqual(source.count(original), 1)
        with tempfile.TemporaryDirectory() as directory:
            wrong = Path(directory) / name
            wrong.write_text(source.replace(original, replacement), encoding="utf-8")
            report = self.verify(wrong, 1)
        self.assertIn(diagnostic, [d["code"] for d in report["diagnostics"]])
        self.assertFalse((report["result"] or {}).get("verified"))

    def test_moduli_example(self):
        self.check_proof("ModuliExample.lath", "moduliExample")

    def test_wrong_property_in_moduli_example(self):
        self.check_rejection("ModuliExample.lath", "implication propertyStep daugavet",
                             "implication propertyStep slice", "proof.implication")

    def test_invariant_cases(self):
        self.check_proof("InvariantCases.lath", "invariantCases")

    def test_wrong_exclusion_in_right_branch(self):
        self.check_rejection("InvariantCases.lath", "contradiction proper full",
                             "contradiction nonzero full", "proof.negation")

    def test_scalar_references_and_counterexamples_on_local_pin(self):
        for name in ("HalfEnvelope.lean", "SquareBound.lean"):
            with self.subTest(name=name):
                subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", EXAMPLES / name],
                               cwd=ROOT, check=True, timeout=120)


if __name__ == "__main__":
    unittest.main()
