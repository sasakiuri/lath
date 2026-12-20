"""Live checks for the local formal-math examples, separate from upstream reproduction."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "docs/milestones"
MANUSCRIPT = EXAMPLES / "InvariantCases.lath"


class FormalMathExamples(unittest.TestCase):
    def verify(self, manuscript, expected_exit):
        proc = subprocess.run(
            ["target/release/lath-preview", "verify", manuscript, "--against",
             EXAMPLES / "InvariantCases.lean", "--json"],
            cwd=ROOT, capture_output=True, timeout=180,
        )
        self.assertEqual(proc.returncode, expected_exit, (proc.stderr, proc.stdout[:500]))
        report = json.loads(proc.stdout)
        self.assertEqual(report["exitCode"], expected_exit)
        return report

    def test_invariant_cases(self):
        result = self.verify(MANUSCRIPT, 0)["result"]
        self.assertIs(result["statementPreserved"], True)
        self.assertIs(result["verified"], True)
        self.assertIs(result["audit"]["audited"], True)
        self.assertEqual(result["obligations"], [])
        self.assertEqual(result["lean"]["axioms"], {"invariantCases": []})

    def test_wrong_exclusion_in_right_branch(self):
        source = MANUSCRIPT.read_text(encoding="utf-8")
        self.assertEqual(source.count("contradiction proper full"), 1)
        with tempfile.TemporaryDirectory() as directory:
            wrong = Path(directory) / MANUSCRIPT.name
            wrong.write_text(source.replace("contradiction proper full", "contradiction nonzero full"),
                             encoding="utf-8")
            report = self.verify(wrong, 1)
        self.assertIn("proof.negation", [d["code"] for d in report["diagnostics"]])
        self.assertFalse((report["result"] or {}).get("verified"))

    def test_square_bound_and_counterexample_on_local_pin(self):
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", EXAMPLES / "SquareBound.lean"],
                       cwd=ROOT, check=True, timeout=120)


if __name__ == "__main__":
    unittest.main()
