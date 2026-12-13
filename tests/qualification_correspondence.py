"""Public checks for the independent specification, MIR and checked endpoints."""

from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
MATCHES = """
real_order nat_addition nat_square typed_numeral typed_function set_inclusion
set_comprehension logical_pair logical_connectives quantified natural_embedding
dependent_definitions real_doubling real_doubling_repeated
""".split()
MUTANTS = """
strengthened_assumption weakened_assumption reordered_assumptions extra_assumption
changed_goal swapped_binders implicit_binder wrong_bound_variable quantifier_order
changed_domain function_codomain changed_body wrong_literal changed_dependency_body
altered_cast foreign_cast_instance foreign_instance foreign_numeral_instance extra_universe real_doubling_changed
""".split()


class CorrespondenceTests(unittest.TestCase):
    def check_group(self, prefix, cases):
        # Enumerate expected IDs separately from the test binary. A successful
        # zero-selection Rust test invocation cannot qualify a group.
        proc = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--lib", "--features", "qualification",
             "--", prefix, "--test-threads=1", "--show-output"],
            cwd=ROOT, capture_output=True, text=True, timeout=300,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        rows = proc.stdout.splitlines()
        self.assertCountEqual(
            [line for line in rows if line.startswith("test ") and " ... " in line],
            [f"test {prefix}{case} ... ok" for case in cases],
        )
        self.assertIn(f"{len(cases)} passed; 0 failed; 0 ignored", proc.stdout)
        return rows

    def test_baseline(self):
        self.check_group("baseline::tests::", (
            "claim_retains_order_and_location_without_an_assumption",
            "definitions_are_ordered_and_cast_the_entire_operand",
            "arithmetic_requires_one_reading_and_never_coerces_implicitly",
            "proposition_and_set_roles_remain_distinct",
            "unknown_or_capturing_names_and_unsupported_items_fail_closed",
        ))

    def test_resolved(self):
        self.check_group("target_mir::tests::", (
            "ordered_definitions_and_claims_retain_names_types_and_ranges",
            "sets_predicates_and_quantified_formulas_use_distinct_typed_operations",
            "unsupported_or_incomplete_targets_fail_closed",
            "unused_premises_and_limits_cannot_disappear",
            "identities_and_structure_evidence_are_required_without_splicing_source_text",
        ))

    def test_core(self):
        self.check_group("core_compare::tests::", (
            "claim_and_proof_positions", "scoped_binders_and_order",
            "graph_sharing_and_numbering", "constants_instances_and_casts",
            "universes_and_metadata", "missing_and_partial_evidence",
            "auxiliary_identity_and_type", "malformed_claim_carriers",
        ))

    def test_live(self):
        lines = self.check_group("correspondence::live::", (
            "checked_endpoints", "source_and_session_controls",
        ))
        expected = [f"K02 {name} matched" for name in MATCHES]
        expected.extend(f"K02 {name} mismatch" for name in MUTANTS)
        expected.append("K02 source_and_session_controls rejected")
        actual = [line for line in lines if line.startswith("K02 ")]
        self.assertCountEqual(actual, expected)
        print(*actual, sep="\n")
