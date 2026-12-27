"""RP05 • Remove the upstream final operator argument and check all three consumers."""

from tests.formal_candidate import ANTHROPIC, ISP, Candidate, Manuscript
from tools.formal_projects import digest


CLAIMS = ("IspMinimal.exists_no_invariant_subspace", "IspMinimal.ℓ2_separable",
          "IspMinimal.ℓ2_not_finiteDimensional", "IspMinimal.theorem")
MAIN = Manuscript("isp-hilbert-spaces/Minimal/Main.lath", "Minimal.Main",
                  ("Minimal.Construction", "Minimal.Limit"), CLAIMS, CLAIMS)


class FinalOperator(Candidate):
    task = "RP05"
    project = ANTHROPIC
    ports = (MAIN, ISP)

    def test_consumers_and_structures(self):
        self.check_replacement(comparator=True)
        self.assertEqual(self.record["retained"],
                         [m for m in ANTHROPIC.modules if m not in ("Minimal.Main", "Solution")])
        self.assertEqual(self.record["comparator"]["targets"], ANTHROPIC.targets)
        audit = self.record["audit"]
        for name, module in audit["modules"].items():
            self.assertEqual(module["inventorySHA256"],
                             self.baseline["audit"]["modules"][name]["inventorySHA256"])
        self.assertEqual(set(audit["modules"][MAIN.module]["reachable"]), set(CLAIMS))
        operator, separable, infinite, existence = self.record["generated"][MAIN.module]["evidence"]["terms"]
        for term in (operator, existence):
            original = self.record["originalHelpers"][term["name"]]
            self.assertEqual(term["body"], original["body"])
        uses = {b["name"]: len(b["directUses"]) for b in operator["binders"]}
        self.assertEqual(uses, {"J": 2, "compatible": 2, "T": 2, "limit": 1, "M": 1,
                                "closed": 1, "invariant": 1})
        density = {b["name"]: b for b in separable["binders"]}
        for key in ("countable", "separableSubspace", "dense", "full", "allPoints"):
            self.assertEqual(len(density[key]["directUses"]), 1)
        dimension = {b["name"]: b for b in infinite["binders"]}
        self.assertEqual(len(dimension["independentFamily"]["directUses"]), 1)
        self.assertEqual(len(dimension["finite"]["instanceUses"]), 1)

    def test_finite_substitution_and_missing_density(self):
        self.reject_step(MAIN, "¬ FiniteDimensional(C, Space)", "¬ FiniteDimensional(C, C)",
                         "Module.Finite")
        self.reject_step(MAIN, "have dense by denseSpan(basis)",
                         "have dense by orthonormal(basis)", "type mismatch")
        source = MAIN.source()
        step = "  have dense by denseSpan(basis)\n"
        self.assertEqual(source.count(step), 1)
        missing = source.replace(step, "")
        with self.assertRaisesRegex(ValueError, "scope.unknown"):
            MAIN.emit(missing)
        self.record["mutations"].append(dict(before=step, after="", source=digest(missing.encode()),
                                             rejected="scope.unknown"))

    def test_hidden_dependency_and_escapes(self):
        self.check_imports()
        for port, imported in ((MAIN, "Solution"), (ISP, "Minimal.Limit")):
            changed = port.source().replace("namespace ", f"import {imported}\nnamespace ")
            with self.assertRaisesRegex(ValueError, "Forbidden import"):
                port.emit(changed)
        with self.assertRaisesRegex(ValueError, "module.reference"):
            MAIN.emit(MAIN.source().replace("HilbertBasis.dense_span", '"IspMinimal.ℓ2_separable"'))
