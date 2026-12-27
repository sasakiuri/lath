"""OA04 • Rebuild ExactModuli, its consumers and Main in one fresh project."""

from tests.formal_candidate import Candidate, DAUGAVET, EXACT, OPENAI, RENORMING


class ExactModuli(Candidate):
    task = "OA04"
    project = OPENAI
    ports = (EXACT, DAUGAVET)

    def test_all_three_proofs(self):
        self.check_replacement(comparator=True)
        self.assertEqual(list(self.record["generated"]), [EXACT.module, DAUGAVET.module])
        self.assertEqual(self.record["retained"], [
            m for m in OPENAI.modules if m not in (EXACT.module, DAUGAVET.module)
        ])
        self.assertEqual(len(self.record["retained"]), 26)
        audit = self.record["audit"]
        self.assertEqual(tuple(self.record["comparator"]["targets"]), OPENAI.targets)
        for name, module in audit["modules"].items():
            original = self.baseline["audit"]["modules"][name]
            self.assertEqual(module["inventorySHA256"], original["inventorySHA256"], name)
        main, existence, example = audit["targets"]
        self.assertIn(RENORMING, main["localProofDependencies"])
        self.assertIn(main["name"], example["localProofDependencies"])
        self.assertIn(existence["name"], example["localProofDependencies"])
        helper, exact = self.record["generated"][EXACT.module]["evidence"]["terms"]
        self.assertEqual(helper["name"], RENORMING)
        self.assertEqual(exact["name"], main["name"])
        self.assertEqual(exact["type"]["instances"], main["challenge"]["instances"])
        self.assertEqual(exact["type"]["nodes"], main["challenge"]["nodes"])
        self.assertEqual(self.record["boundary"][existence["name"]]["helpers"], [])
        for entry in (main, example):
            self.assertEqual(self.record["boundary"][entry["name"]]["helpers"], [RENORMING])

    def test_forbidden_imports_and_admissions(self):
        self.check_imports()
        for port in self.ports:
            other = DAUGAVET if port == EXACT else EXACT
            with self.assertRaisesRegex(ValueError, "Forbidden import"):
                port.emit(port.source().replace("namespace ", f"import {other.module}\nnamespace "))

    def test_modulus_and_strict_positivity(self):
        before = "oneSidedModulus(normSeminorm(ℝ, E), t) = max(0, t - 2)"
        self.reject_step(EXACT, before, before.replace("t - 2", "t - 1"), "Type mismatch")
        self.reject_step(EXACT, "0 < t →\n      averagedModulus",
                         "0 ≤ t →\n      averagedModulus", "type mismatch")
        self.reject_step(EXACT, "pair(unitImage,", "pair(unit,", "type mismatch")

    def test_quantifiers_and_closure(self):
        # Specializing to 1 still gives a provable theorem. The independent
        # goal must reject it even though Lean reports no remaining goals.
        source = EXACT.source()
        begin = source.index("(∀ t : ℝ, 0 < t →")
        end = source.index("    second part\n      by no_equivalent_auc")
        before = source[begin:end]
        after = before.replace("(∀ t : ℝ, 0 < t →\n      averagedModulus", "(averagedModulus")
        after = after.replace("E), t)", "E), 1)").replace("max(t / 2, t - 1)", "max(1 / 2, 1 - 1)")
        after = after.replace("max(0, t - 2)", "max(0, 1 - 2)")
        after = after.replace("      take t\n      assume positive\n      by centers",
                              "      by centers").replace("daugavet, positive)",
                                                         "daugavet, (onePositive : (0 : ℝ) < 1))")
        self.reject_valid_change(EXACT, before, after, OPENAI.targets[0], "Changed statement")
        premise = "  assume _ : IsClosed((E : Set(Lp(ℝ, 1, measure))))\n"
        self.reject_valid_change(EXACT, premise, "", OPENAI.targets[0], "Changed statement")
