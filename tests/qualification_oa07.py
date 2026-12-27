"""OA07 • Reconstruct the closed subspace and both uses of the existence proof."""

from tests.formal_candidate import DAUGAVET, EXACT, OPENAI, wrong_step
from tests.formal_emission import compile_module
from tests.formal_library import LibraryCandidate
from tests.formal_proofs import observe


FINITE = "OAI.Analysis.Daugavet.FiniteCoordinates"
SLICES = "OAI.Analysis.Daugavet.LimitingSlices"
KW = "OAI.ExactModuli.KW."


class Construction(LibraryCandidate):
    task = "OA07"
    project = OPENAI
    ports = (EXACT, DAUGAVET)
    modules = OPENAI.modules[:7] + OPENAI.modules[8:-1]

    def test_all_declarations_and_consumers(self):
        self.check_library((), 489)
        self.check_imports()
        self.assertEqual(self.record["generated"].keys(), set(OPENAI.modules))
        library = self.record["library"]
        self.assertEqual(sum(library["modules"][m]["count"] for m in OPENAI.modules[18:-1]), 199)
        modes = library["comparisons"]
        self.assertEqual(len(modes), 493)
        for name in ("kwMeasure_probability", "atomL1_near_additive", "productOperator_control",
                     "joinedL1_range", "finite_dimensional_enlargement", "step_estimates",
                     "stageSpace_strictMono", "constructedSpace_closed",
                     "constructedSpace_infiniteDimensional", "constructedSpace_measurePrecompact",
                     "constructedSpace_unitSlice", "constructedSpace_daugavet"):
            self.assertEqual(modes[KW + name], "identical")
        self.assertEqual(modes[KW + "stages._unsafe_rec"], "totalEquation")
        for name in OPENAI.targets:
            self.assertEqual(modes[name], "identical")

    def test_missing_probability_instance(self):
        # Keep the theorem and its proof intact. Remove only its registration.
        name = KW + "kwMeasure_probability"
        source = self.sources[FINITE]
        registration = f'"{name}" instance 1000\n'
        self.assertEqual(source.count(registration), 1)
        self.assertEqual(self.library["declarations"][name]["instance"], 1000)
        probe = ("\ntheorem ProbabilityTest : MeasureTheory.IsProbabilityMeasure "
                 "OAI.ExactModuli.kwMeasure := by infer_instance\n")

        def instance(row):
            graph = row["bodyExpr"]
            nodes = graph["nodes"]
            root = nodes[graph["root"]]
            self.assertEqual((root["kind"], root["binderInfo"]), ("app", "Lean.BinderInfo.instImplicit"))
            return nodes[root["argument"]]

        positive = observe(self.lean, "import " + FINITE + "\n" + probe, ("ProbabilityTest",),
                           (OPENAI.challenge,), label="InstanceCheck", spine=True, details=instance)
        [term] = positive["terms"]
        self.assertEqual(term["application"]["head"], "inferInstance")
        self.assertEqual(term["details"], dict(kind="const", levels=[], name=name))
        changed = source.replace(registration, f'"{name}"\n')
        code, receipt = compile_module(OPENAI, FINITE, changed, self.library, self.scalar)
        self.assertIn(name, receipt["targets"])
        outcome = wrong_step(self.lean, code.decode() + probe, "failed to synthesize")
        self.assertIn("IsProbabilityMeasure", outcome["error"])
        self.record.setdefault("mutations", []).append(
            dict(module=FINITE, removed=registration, source=receipt["source"], positive=positive,
                 **outcome))

    def test_reversed_slice_witness(self):
        # The same witness must not certify ℓ(u) < α in place of α < ℓ(u).
        self.reject_argument(
            SLICES, "unit_in_nonempty_slice",
            "OfNat_ofNat_3), lt_3(X, inst, inst_2, ell, alpha, u)",
            "OfNat_ofNat_3), lt_2(coe_4(X, inst, inst_2)(ell, u), alpha)",
            "declaration type mismatch, 'OAI.ExactModuli.unit_in_nonempty_slice'")
