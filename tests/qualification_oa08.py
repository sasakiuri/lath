"""OA08 • Rebuild all 28 Daugavet modules twice from Lath manuscripts."""

from tests.formal_candidate import DAUGAVET, EXACT, OPENAI
from tests.formal_complete import CompleteCandidate


class DaugavetProject(CompleteCandidate):
    task = "OA08"
    project = OPENAI
    ports = (EXACT, DAUGAVET)
    modules = OPENAI.modules[:7] + OPENAI.modules[8:-1]

    def check_daugavet(self):
        self.check_complete(489)
        self.assertEqual(len(self.staging["generated"]), 28)
        self.assertEqual(self.staging["retained"], [])
        comparisons = self.record["library"]["comparisons"]
        self.assertEqual(len(comparisons), 493)
        targets = ("OAI.ExactModuli.exact_main", "OAI.ExactModuli.kadets_werner_existence",
                   "OAI.ExactModuli.exact_example")
        self.assertEqual(self.record["comparator"]["targets"], targets)
        for name in targets:
            self.assertEqual(comparisons[name], "identical")


class First(DaugavetProject):
    def test_complete_solution(self):
        self.check_daugavet()

    def test_hidden_original(self):
        self.reject_hidden(DAUGAVET)

    def test_missing_slice_witness(self):
        self.reject_missing("OAI.Analysis.Daugavet.LimitingSlices", "unit_in_nonempty_slice")

    def test_stale_coordinates(self):
        self.reject_stale("OAI.Analysis.Daugavet.FiniteCoordinates")


class Second(DaugavetProject):
    first = First
    output_suffix = "-rebuild"

    def test_independent_rebuild(self):
        self.check_daugavet()
