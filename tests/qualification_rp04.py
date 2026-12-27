"""RP04 • Rebuild the entire Solution module against the published Minimal library."""

from tests.formal_candidate import ANTHROPIC, ISP, Candidate


class Solution(Candidate):
    task = "RP04"
    project = ANTHROPIC
    ports = (ISP,)

    def test_all_three_proofs(self):
        self.check_replacement(comparator=True)
        self.assertEqual(list(self.record["generated"]), ["Solution"])
        self.assertEqual(self.record["retained"], [*self.project.library, "Statement"])
        audit = self.record["audit"]
        self.assertEqual(audit["modules"], self.baseline["audit"]["modules"])
        self.assertEqual(audit["graphSHA256"], self.baseline["audit"]["graphSHA256"])
        concrete, negative, existential = audit["targets"]
        self.assertEqual(concrete["localProofDependencies"],
                         ["IspMinimal.exists_no_invariant_subspace"])
        self.assertIn("IspMinimal.ℓ2_separable", negative["localProofDependencies"])
        self.assertIn("IspMinimal.ℓ2_not_finiteDimensional", negative["localProofDependencies"])
        self.assertEqual(existential["localProofDependencies"], ["IspMinimal.theorem"])
        self.assertEqual(tuple(self.record["comparator"]["targets"]), ISP.claims)

    def test_concrete_and_existential_spaces(self):
        for before, after, target in (("operator", "existence", "Statement.OnL2"),
                                      ("existence", "operator", "Statement.HilbertSpaceForm")):
            error = self.reject_step(ISP, f"by {before}", f"by {after}", "Type mismatch")
            self.assertIn(f"but is expected to have type\n  {target}", error)
        self.reject_valid_change(ISP, "show HilbertSpaceForm\nproof\n  by existence",
                                 "show OnL2\nproof\n  by operator",
                                 ISP.claims[2], "Changed statement")

    def test_forbidden_imports_and_admissions(self):
        self.check_imports()
        for forbidden in ("Solution", "Challenge"):
            changed = ISP.source().replace("namespace Solution",
                                           f"  import {forbidden}\nnamespace Solution")
            with self.assertRaisesRegex(ValueError, "Forbidden import|module.import"):
                ISP.emit(changed)
        alias = ISP.source().replace("IspMinimal.theorem", "Solution.onL2")
        with self.assertRaisesRegex(ValueError, "module.reference"):
            ISP.emit(alias)
