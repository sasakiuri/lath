"""RP03 • Prove the negative answer without the upstream Solution module."""

from dataclasses import replace

from tests.formal_candidate import ANTHROPIC, ISP, Candidate, scalar


class Contradiction(Candidate):
    task = "RP03"
    project = ANTHROPIC
    ports = (replace(ISP, claims=(ANTHROPIC.targets[1],)),)

    def test_forbidden_imports_and_admissions(self):
        self.check_imports()

    def test_invariant_space(self):
        self.check_replacement(comparator=False)
        [proof] = self.record["generated"]["Solution"]["evidence"]["terms"]
        self.assertEqual(proof["name"], "Solution.not_ISP")
        variables = {b["name"]: b for b in proof["binders"]}
        for name, typ in (
            ("property", "Statement.ISP"), ("T", "IspMinimal.ℓ2 →L[ℂ] IspMinimal.ℓ2"),
            ("M", "Submodule ℂ Statement.L2"), ("closed", "IsClosed ↑M"),
            ("nonzero", "M ≠ ⊥"), ("proper", "M ≠ ⊤"),
            ("invariant", "∀ x ∈ M, T x ∈ M"), ("bottom", "M = ⊥"), ("whole", "M = ⊤"),
        ):
            self.assertEqual(variables[name]["type"], typ)
            self.assertEqual(len(variables[name]["directUses"]), 1)
        [instance] = [x for x in proof["binders"] if x["instanceUses"]]
        self.assertEqual(instance["type"], "TopologicalSpace.SeparableSpace IspMinimal.ℓ2")
        self.assertEqual(len(instance["instanceUses"]), 1)

    def test_project_scalar(self):
        self.record["scalar"] = scalar(self.lean, self.project)

    def test_swapped_exclusions_and_extra_premise(self):
        [port] = self.ports
        for before, after in (("nonzero bottom", "proper bottom"),
                              ("proper whole", "nonzero whole")):
            error = self.reject_step(port, before, after, "type mismatch")
            self.assertIn("M = ⊥", error)
            self.assertIn("M = ⊤", error)
        self.reject_step(port, "  use instance separable\n", "", "SeparableSpace")
        self.reject_valid_change(port, "  show ¬ ISP\nproof\n  assume property",
                                 "  assume property : ISP\n  show ¬ ISP\nproof\n  assume second",
                                 port.claims[0], "Changed statement")
