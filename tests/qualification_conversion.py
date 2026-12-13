"""Require all public T02 outcomes, including retained and unsupported inputs."""

from pathlib import Path
import subprocess
import unittest

from tests.qualification_import import IMPORTED, UNSUPPORTED

ROOT = Path(__file__).resolve().parents[1]
NATURAL = set("split strict wrapped predicate cast comprehension intersection conjunction tuple".split())
RETAINED = """
larger split_bound step_bound strict_bound successor logic sets witnesses
algebra alternate_choice
""".split()
REJECTED = """
wrong_premise reversed_subset escaped_branch changed_witness early_witness
swapped_pair wrong_part wrong_direction wrong_choice wrong_contradiction
wrong_induction chain_gap changed_body wrong_application unknown_name
capture unapproved_axiom command ambiguous_argument
""".split()
INCOMPLETE = "named_hole sorry admit unfinished_dependency".split()


class ConversionTests(unittest.TestCase):
    def group(self, names, expected, *, unit=False, ordered=True):
        target = ["--lib"] if unit else ["--test", "conversion"]
        cases = ["conversion::"] if unit else ["--exact", *names]
        process = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--features", "qualification",
             *target, "--", *cases, "--test-threads=1", "--show-output"],
            cwd=ROOT, capture_output=True, text=True, timeout=900,
        )
        self.assertEqual(process.returncode, 0, process.stderr + process.stdout)
        lines = process.stdout.splitlines()
        self.assertCountEqual(
            [line for line in lines if line.startswith("test ") and " ... " in line],
            [f"test {name} ... ok" for name in names],
        )
        self.assertIn(f"{len(names)} passed; 0 failed; 0 ignored", process.stdout)
        observed = [line[4:] for line in lines if line.startswith("T02 ")]
        if ordered:
            self.assertEqual(observed, expected)
        else:
            self.assertCountEqual(observed, expected)
        for item in names if unit else observed:
            print("T02", item)

    def test_lean(self):
        self.assertEqual(len(IMPORTED), 20)
        self.assertTrue(NATURAL < set(IMPORTED))
        self.group(
            ["lean_inventory", "representation_and_archives"],
            [f"lean {name} {'natural' if name in NATURAL else 'structured'}" for name in IMPORTED]
            + ["premise left 1", "premise right 0", "comments structured", "reverse structured",
               "opaque retained", "mixed retained"],
        )

    def test_mathlib(self):
        # Byte offsets from the beginning of each pinned declaration range.
        self.group(["public_mathlib_calibration"], [
            "sample Function.mt unsupported 0 Unsupported declaration kind",
            "sample congr_arg_heq unsupported 23 Unsupported Lean token",
            "sample Set.mem_of_mem_of_subset unsupported 34 Unsupported Lean token",
            "sample SetCoe.forall unsupported 31 Unsupported Lean token",
            "sample Nat.exists_dvd_of_not_prime2 unsupported 90 Unsupported Lean token",
            "sample Nat.Prime.eq_two_or_odd unsupported 67 Unsupported Lean token",
            "sample mul_left_comm unsupported 73 Unsupported Lean token",
            "sample inv_unique unsupported 25 Unknown name or unsupported application",
            "sample Real.continuous_exp unsupported 25 Unknown name or unsupported application",
            "sample Real.tendsto_exp_atTop unsupported 182 Unsupported Lean token",
        ])

    def test_mismatches(self):
        self.group(
            [
                "conversion::tests::locates_all_items_outside_the_standalone_conversion",
                "conversion::tests::rejects_changed_or_missing_proof_evidence",
                "conversion::tests::checks_archive_identity_without_trusting_verdicts",
                "conversion::tests::rejects_stale_or_reordered_sessions",
            ],
            [], unit=True,
        )
        self.group(
            ["checked_counterexamples"],
            ["unchanged converted", "candidate_title retained"] + [
                "mismatch " + name for name in
                ("premise", "visibility", "assumption", "definition", "cast", "order", "omission")
            ],
        )

    def test_preflight(self):
        self.assertEqual(len(UNSUPPORTED), 66)
        # T01 groups the source list by construction. Its manifest groups it by topic.
        self.group(
            ["preflight_and_failures"],
            ["unsupported " + name for name in UNSUPPORTED]
            + ["legacy_lean " + name for name in ("done", "sorry", "axiom", "def", "block", "trailing")]
            + ["zero_unsupported_requests", "rejected bad_proof", "rejected unexpected_auxiliary",
               "closed unavailable"],
            ordered=False,
        )

    def test_reverse(self):
        self.assertEqual((len(RETAINED), len(REJECTED), len(INCOMPLETE)), (10, 19, 4))
        self.group(
            ["explicit_manuscripts"],
            ["lath constant converted", "lath equality converted", "private retained",
             "title retained"]
            + [f"lath {name} retained" for name in RETAINED]
            + [f"lath {name} rejected" for name in REJECTED]
            + [f"lath {name} incomplete" for name in INCOMPLETE],
        )
        prefixes = []
        files = sorted((ROOT / "examples").glob("*.lath"))
        self.assertEqual(len(files), 5)
        for file in files:
            lines = file.read_text(encoding="utf8").splitlines()
            if lines[0].startswith("define "):
                lines = lines[next(i for i, line in enumerate(lines) if line.startswith("theorem ")):]
            prefixes.extend(f"{file.stem}.{i}" for i in range(len(lines)))
        self.assertEqual(len(prefixes), 54)
        self.group(
            ["legacy_lath_boundaries"],
            ["legacy_lath " + name for name in
             prefixes + ["omission", "partial", "break.13", "break.133", "break.8232", "break.8233"]],
        )
