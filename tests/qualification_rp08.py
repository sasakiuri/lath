"""RP08 • Regenerate the complete ISP solution twice from native Lath inputs."""

from tests.formal_candidate import ANTHROPIC, ISP
from tests.formal_complete import CompleteCandidate
from tests.qualification_rp05 import MAIN


class OperatorProject(CompleteCandidate):
    task = "RP08"
    project = ANTHROPIC
    ports = (MAIN, ISP)
    modules = ANTHROPIC.modules[:10]


class First(OperatorProject):
    def test_complete_solution(self):
        self.check_complete(586)

    def test_hidden_original(self):
        self.reject_hidden(MAIN)

    def test_missing_support(self):
        self.reject_missing("Minimal.Limit", "no_invariant_subspace")

    def test_stale_tower(self):
        self.reject_stale("Minimal.Tower")


class Second(OperatorProject):
    first = First
    output_suffix = "-rebuild"

    def test_independent_rebuild(self):
        self.check_complete(586)
