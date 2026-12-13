"""Require every public dependency, policy, verdict and isolation control."""

from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
OUTCOMES = {
    "verified": "natural_control hidden_dependencies",
    "audited": "theorem_delta",
    "incomplete": "hole sorry admit unfinished_dependency",
    "rejected": (
        "unauthorized_axiom hidden_axiom proof_rejection "
        "forward_conversion reverse_conversion"
    ),
    "unavailable": (
        "unknown_state missing_graph missing_root missing_interpretation missing_proof "
        "missing_axioms unknown_axiom extra_dependency stale_revision stale_unit "
        "replayed_request ordinary_reply cancelled deadline closed_session"
    ),
}


class AuditTests(unittest.TestCase):
    def group(self, prefix, cases, observations=()):
        proc = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--lib", "--features", "qualification",
             "--", prefix, "--test-threads=1", "--show-output"],
            cwd=ROOT, capture_output=True, text=True, timeout=600,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        lines = proc.stdout.splitlines()
        self.assertCountEqual(
            [row for row in lines if row.startswith("test ") and " ... " in row],
            [f"test {prefix}{case} ... ok" for case in cases],
        )
        self.assertIn(f"{len(cases)} passed; 0 failed; 0 ignored", proc.stdout)
        observed = [row for row in lines if row.startswith("K03 ")]
        self.assertCountEqual(observed, observations)
        for row in observed:
            print(row)

    def test_closure(self):
        self.group("closure::tests::", (
            "requires_explicit_opt_in", "reachable_inventory_with_cycles",
            "lifted_proofs_and_projections", "rejects_changed_nodes_and_edges",
            "rejects_wrong_axiom_sets", "rejects_incomplete_graphs",
        ))

    def test_isolation(self):
        self.group("isolation::", ("serial_replay",), ("K03 serial 100 matched",))

    def test_policy(self):
        self.group("mir::premises::tests::", (
            "approval_is_exact_and_transitive", "invalid_uses_still_fail",
            "open_and_rejected_dependencies_propagate",
            "approvals_cannot_alias_other_bindings", "approved_axioms_are_checked_as_typed_premises",
        ))

    def test_verdicts(self):
        self.group("correspondence::audit::live::", (
            "damaged_or_stale_audits", "definitions_and_hidden_proofs", "source_and_proof_faults",
        ), [f"K03 {case} {state}" for state, group in OUTCOMES.items() for case in group.split()])
