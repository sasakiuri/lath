"""OA08 • Rebuild all 28 Daugavet modules twice from Lath manuscripts."""

import json
import subprocess

from tests.formal_candidate import DAUGAVET, EXACT, OPENAI, PREVIEW, ROOT
from tests.formal_complete import CompleteCandidate
from tools.formal_projects import digest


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
        # A later declaration in this module still refers to the missing
        # witness. The frontend must stop before it can emit a roster.
        module = "OAI.Analysis.Daugavet.LimitingSlices"
        theorem = "unit_in_nonempty_slice"
        data = self.remove_theorem(module, theorem).encode()
        reference = (theorem + "{0}").encode()
        self.assertEqual(data.count(reference), 1)
        lo = data.index(reference)
        issue = dict(code="scope.unknown", span=[lo, lo + len(reference)])
        proc = subprocess.run([PREVIEW, "explicit-arguments"], input=data, cwd=ROOT,
                              capture_output=True, timeout=300)
        self.assertEqual((proc.returncode, proc.stderr), (2, b""))
        self.assertEqual(json.loads(proc.stdout), dict(
            state="rejected", verified=False, complete=False, diagnostics=[issue],
            emission=None, mir=None))
        self.record.setdefault("mutations", []).append(
            dict(module=module, removed=theorem, source=digest(data), rejected=issue))

    def test_incomplete_roster(self):
        # The last declaration has no remaining local users, so this
        # independent omission reaches the inventory check.
        self.reject_missing("OAI.Analysis.Daugavet.LimitingSlices", "constructedSpace_daugavet")

    def test_stale_coordinates(self):
        self.reject_stale("OAI.Analysis.Daugavet.FiniteCoordinates")


class Second(DaugavetProject):
    first = First
    output_suffix = "-rebuild"

    def test_independent_rebuild(self):
        self.check_daugavet()
