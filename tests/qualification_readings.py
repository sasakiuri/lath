"""Require every T03 endpoint, explicit fallback and refusal by name."""

import json
from pathlib import Path
import subprocess
import unittest

from tests.qualification_conversion import INCOMPLETE, REJECTED, RETAINED
from tests.qualification_import import IMPORTED, UNSUPPORTED
from tests.spec_catalog import lean_example
from tools.spec_catalog import METHODS, method_source

ROOT = Path(__file__).resolve().parents[1]

# These expected classes describe the hand-written proofs. A successful
# replay of another proof, or mere byte recovery, cannot satisfy this table.
NATURAL = set("""
larger split step strict successor direct refl wrapped intro predicate cast
comprehension intersection conjunction tuple function
""".split())
STRUCTURED = {"quoted", "indented", "nested_application", "calculation_terms"}


class ReadingsTests(unittest.TestCase):
    def check_group(self, cases, expected, *, internal=False, ordered=True):
        target = ["--lib"] if internal else ["--test", "readings"]
        result = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--features", "qualification",
             *target, "--", "--exact", *cases, "--show-output", "--test-threads=1"],
            cwd=ROOT, capture_output=True, text=True, timeout=900,
        )
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        lines = result.stdout.splitlines()
        self.assertCountEqual(
            [line for line in lines if line.startswith("test ") and " ... " in line],
            [f"test {case} ... ok" for case in cases],
        )
        self.assertIn(f"{len(cases)} passed; 0 failed; 0 ignored", result.stdout)
        observed = [line[4:] for line in lines if line.startswith("T03 ")]
        if ordered:
            self.assertEqual(observed, expected)
        else:
            self.assertCountEqual(observed, expected)
        for row in cases if internal else observed:
            print("T03", row)

    def test_lean(self):
        self.assertEqual((len(IMPORTED), len(NATURAL), len(STRUCTURED)), (20, 16, 4))
        self.assertEqual(NATURAL | STRUCTURED, set(IMPORTED))
        self.assertFalse(NATURAL & STRUCTURED)
        self.check_group(["checked_readings"], [
            f"{direction} {case} {'natural' if case in NATURAL else 'structured'}"
            for case in IMPORTED for direction in ("lean", "regenerated")
        ])
        self.check_group(["choices_and_limits"], [
            "choice left h 1", "choice right k 0", "choice symmetry natural",
            "choice alternate structured", "choice exhausted structured", "choice comments natural",
        ])

    def test_reverse(self):
        supported = "larger split_bound step_bound strict_bound successor".split()
        opaque = "logic sets witnesses algebra alternate_choice".split()
        self.assertEqual(supported + opaque, RETAINED)
        self.assertEqual((len(REJECTED), len(INCOMPLETE)), (19, 4))
        self.check_group(["reverse"], [
            "lath constant natural", "lath equality natural",
            "lath private retained conversion.visibility",
            "lath title retained conversion.unrepresented",
            *[f"lath {case} natural" for case in supported],
            *[f"lath {case} retained conversion.import" for case in opaque],
            *[f"lath {case} rejected" for case in REJECTED],
            *[f"lath {case} incomplete" for case in INCOMPLETE],
        ])
        self.check_group(["shadowed_library_name"], ["lath shadow retained conversion.presentation"])
        self.check_group(["canonical_examples"], [
            f"canonical {name} natural" for name in supported
        ])
        # The N02 reference file is a fragment. Isolated admissions can
        # never confer success on the original file or the method corpus.
        declarations = (
            "autoExchangeConjuncts autoBothDirections autoExchangeAlternatives "
            "autoConcludeByCases autoContraposition autoContradiction autoEliminateFalse "
            "autoIntroduceDoubleNegation autoEliminateDoubleNegation"
        ).split()
        isolated = {"autoBothDirections", "autoContradiction", "autoEliminateFalse"}
        reference = ["reference bare unsupported", "reference wrapped unsupported",
                     "reference logic retained"]
        for name in declarations:
            for language in ("lean", "lath"):
                pair = "unsupported unsupported" if language == "lean" else "retained opaque"
                if name in isolated:
                    pair = "converted natural"
                reference.append(f"reference {name} {language} {pair}")
        self.check_group(["logic_reference"], reference)

    def test_comparison(self):
        differences = {
            "premise": "bodyExpr", "automatic": "bodyExpr", "nested": "bodyExpr",
            "tactic": "bodyExpr", "assumption": "typeExpr", "definition": "bodyExpr",
            "cast": "bodyExpr", "order": "name", "omission": "declarations",
            "visibility": "visibility",
        }
        self.check_group(["changed_endpoints"], [
            "proposal same natural", "proposal explicit structured",
            *[f"proposal {case} mismatch {field}" for case, field in differences.items()],
            "proposal title retained",
        ])
        self.check_group(["selective_fallback"], ["proposal selective structured"])
        self.check_group(["branch_and_explicit"], [
            "branch twice natural", "branch explicit_methods structured",
        ])
        self.check_group(["guided_readings", "mathematical_reasoning"], [
            "guided different_route mismatch", "guided larger natural", "guided reasoning natural",
        ])
        self.check_group(["semantic_examples"], [
            "example methods lean", "example methods compared", "example methods lath",
            "example recovered lath", "example clearly lath", "example maps lath",
        ])

    def test_catalog(self):
        cases = [{"method": method, "lean": lean_example(pair), "lath": method_source(method)}
                 for method, pair in METHODS.items()]
        path = ROOT / "crates/lath/tests/common/readings.json"
        self.assertEqual(len(cases), 42)
        self.assertEqual(json.loads(path.read_text(encoding="utf8")), cases)
        batches = ["foundational", "rearrangement", "arithmetic", "order", "sign", "embedding"]
        for group, label in enumerate(batches):
            indices = range(group * 7, group * 7 + 7)
            self.check_group([label + "_methods"], [
                *[f"preflight {i} admitted" for i in indices],
                *[f"method {i} {direction} natural {cases[i]['method']}"
                  for i in indices for direction in ("lean", "lath")],
            ], ordered=False)

    def test_failures(self):
        self.assertEqual(len(set(UNSUPPORTED)), 66)
        self.check_group(["failures"], [
            *[f"inert {case} unsupported" for case in UNSUPPORTED],
            "failure zero_requests", "failure proof rejected", "failure auxiliary audit_failed",
            "failure opaque retained", "failure mixed retained", "failure closed unavailable",
        ], ordered=False)

    def test_integrity(self):
        self.check_group([
            "reading_tests::scoped_applications",
            "reading_tests::missing_evidence",
            "reading_tests::readings_and_fallback",
            "conversion::tests::rejects_changed_or_missing_proof_evidence",
        ], [], internal=True)
