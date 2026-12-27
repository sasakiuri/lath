"""OA06 • Replace product models and the whole-ball estimates through Recovery."""

from tests.formal_candidate import DAUGAVET, EXACT, OPENAI
from tests.formal_emission import compile_module
from tests.formal_library import LibraryCandidate, check_generated
from tools.formal_projects import digest


TAIL = "OAI.Analysis.Daugavet.TailEstimates"
INPUT = "OAI.Analysis.Daugavet.Multipliers"


class Concentration(LibraryCandidate):
    task = "OA06"
    project = OPENAI
    ports = (EXACT, DAUGAVET)
    modules = OPENAI.modules[:7] + OPENAI.modules[8:18]

    def test_all_declarations_and_consumers(self):
        self.check_library(OPENAI.modules[18:-1], 290)
        library = self.record["library"]
        self.assertEqual(sum(library["modules"][m]["count"] for m in OPENAI.modules[8:18]), 161)
        for name in ("integrable_multiplier", "integral_multiplier", "independent_symmetric_sum_tail",
                     "expected_max_le_expected_abs_sum", "heavy_tail", "measurePreserving_selectRows",
                     "coefficient_bound_108", "near_additivity", "whole_ball_approximation",
                     "multiplier_averages"):
            self.assertEqual(library["comparisons"]["OAI.ExactModuli.KW." + name], "identical")
        self.assertEqual(library["comparisons"]["OAI.ExactModuli.unitSlice_daugavet"], "identical")

    def test_changed_tail_estimate(self):
        # In the tail bound for the finite sum, replace 1 + 2/(2-p)
        # by 1 + 1/(2-p). Keep the hypotheses and the proof unchanged.
        self.reject_argument(
            TAIL, "independent_symmetric_sum_tail",
            "hDiv_3(hSub_3(p))", "hDiv_2(OfNat_ofNat_16, hSub_3(p))",
            "declaration type mismatch, 'OAI.ExactModuli.KW.independent_symmetric_sum_tail'")

    def test_stale_import(self):
        # The source must import exactly the pinned predecessor.
        source = self.sources[TAIL]
        line = "import " + INPUT
        self.assertEqual(source.count(line), 1)
        stale = source.replace(line, "import OAI.Analysis.Daugavet.SliceCharacterization")
        with self.assertRaisesRegex(ValueError, "Foreign explicit import"):
            compile_module(OPENAI, TAIL, stale, self.library, self.scalar)
        # Also check an unchanged import with the original object's digest.
        original = self.baseline["objects"][INPUT]
        candidate = self.artifacts[INPUT]
        self.assertNotEqual(original, candidate)
        mixed = {**self.artifacts, INPUT: original}
        with self.assertRaisesRegex(ValueError, "Stale original object " + INPUT):
            check_generated(self.record["generated"], self.library, self.baseline["objects"], mixed)
        self.record.setdefault("mutations", []).extend((
            dict(module=TAIL, source=digest(stale.encode()), rejected="Foreign explicit import"),
            dict(module=TAIL, dependency=INPUT, current=candidate, stale=original,
                 rejected="Stale original object"),
        ))
