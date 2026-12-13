"""Public Lean import cases. Require an exact inventory and real worker checks."""

from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
IMPORTED = """
larger split step strict successor direct refl quoted indented wrapped intro
predicate cast comprehension intersection conjunction tuple nested_application
calculation_terms function
""".split()
UNSUPPORTED = """
empty no_import wrong_import extra_import suffix_import no_declaration axiom
opaque unsafe instance modifier namespace options initializer macro directive
after_valid duplicate after_comment block_comment smuggled admission alias
admission_term quoted_head nested native tactic embedded tactic_term def_type
def_body quoted_injection literal unfinished refl_tail refl_trailing no_reason
broken_header placeholder hidden_direct no_intro_name witness_admission
branch_tactic branch_extra induction_rule case_tactic calc_tactic empty_link
def_command reserved_local reserved_class reserved_infix forward_ref shadow
bad_tuple bad_cast bad_set bad_function bad_power bad_reflexivity late_directive
long_name long_number deep_term oversize
""".split()


class ImportTests(unittest.TestCase):
    def check_group(self, group, names, expected, *, unit=False):
        target = ["--lib"] if unit else ["--test", "lean_import"]
        process = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--features", "qualification",
             *target, "--", f"{group}::", "--test-threads=1", "--show-output"],
            cwd=ROOT, capture_output=True, text=True, timeout=300,
        )
        self.assertEqual(process.returncode, 0, process.stderr + process.stdout)
        lines = process.stdout.splitlines()
        self.assertCountEqual(
            [line for line in lines if line.startswith("test ") and " ... " in line],
            [f"test {group}::{name} ... ok" for name in names],
        )
        self.assertIn(f"{len(names)} passed; 0 failed; 0 ignored", process.stdout)
        observed = [line for line in lines if line.startswith("T01 ")]
        self.assertCountEqual(observed, expected)
        if unit:
            print(*(f"T01 unit {name}" for name in names), sep="\n")
        else:
            print(*observed, sep="\n")

    def test_boundaries(self):
        self.check_group(
            "lean_import::tests",
            (
                "comments_and_unicode_ranges_survive_without_replaying_comments",
                "unsupported_suffix_or_branch_blocks_the_whole_document",
                "expressions_and_branch_bindings_have_lexical_extent",
                "reject_reserved_tokens_higher_order_domains_and_inaccessible_variables",
                "numerical_and_structural_limits_fail_before_request_creation",
                "original_locations_follow_reconstructed_identifier_widths",
            ),
            [], unit=True,
        )
        self.check_group(
            "boundaries", ("point_to_the_offending_input", "reject_before_elaboration"),
            [f"T01 unsupported {case}" for case in UNSUPPORTED],
        )

    def test_live(self):
        self.check_group(
            "live",
            ("public_sources_and_original_premise", "no_unsupported_request_and_fresh_command_states"),
            [f"T01 imported {case}" for case in IMPORTED]
            + [f"T01 inert {case}" for case in UNSUPPORTED]
            + [
                "T01 evidence premise_identity",
                "T01 evidence zero_unsupported_requests",
                "T01 evidence rejected_proof",
                "T01 evidence extra_declarations",
                "T01 evidence closed_session",
            ],
        )

    def test_locations(self):
        self.check_group(
            "locations", ("declaration_and_proof_inventory", "original_bytes_and_ranges"),
            [f"T01 inspected {case}" for case in IMPORTED],
        )
