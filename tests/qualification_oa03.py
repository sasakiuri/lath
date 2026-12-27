"""OA03 • Both Main proofs from Lath with the published supporting library."""

from tests.formal_candidate import DAUGAVET, OPENAI, Candidate, scalar


class DaugavetMain(Candidate):
    task = "OA03"
    project = OPENAI
    ports = (DAUGAVET,)

    def test_forbidden_imports_and_admissions(self):
        self.check_imports()

    def test_project_scalar(self):
        self.record["scalar"] = scalar(self.lean, self.project)

    def test_same_subspace(self):
        self.check_replacement(comparator=False)
        construction, example = self.record["generated"][DAUGAVET.module]["evidence"]["terms"]
        self.assertEqual((construction["name"], example["name"]), DAUGAVET.claims)
        [instance] = [b for b in example["binders"] if b["instanceUses"]]
        self.assertEqual(instance["type"], "MeasureTheory.IsProbabilityMeasure OAI.ExactModuli.kwMeasure")
        self.assertEqual(len(instance["instanceUses"]), 1)
        variables = {b["name"]: b for b in example["binders"]}
        self.assertIn("Submodule ℝ", variables["E"]["type"])
        for name in ("E", "closed", "infinite", "precompact", "daugavet"):
            self.assertEqual(len(variables[name]["directUses"]), 2)
        for name in ("slice", "pointwise", "centers", "obstruction"):
            self.assertEqual(len(variables[name]["directUses"]), 1)

    def test_witness_premise_and_instance(self):
        self.reject_step(DAUGAVET, "by construction E, closed", "by construction space, closed",
                         "type mismatch")
        error = self.reject_step(DAUGAVET, "infinite, precompact, daugavet)",
                                 "infinite, precompact, slice)", "type mismatch")
        self.assertIn("UnitSliceProperty", error)
        self.assertIn("Daugavet", error)
        self.reject_valid_change(DAUGAVET, "let instance probability", "use instance probability",
                                 DAUGAVET.claims[1], "Changed proof")
