"""OA05 • The first eight Daugavet modules and all three of their consumers."""

from tests.formal_candidate import DAUGAVET, EXACT, OPENAI, wrong_step
from tests.formal_library import LibraryCandidate
from tools.formal_projects import digest


UPPER = "OAI.Analysis.Daugavet.UpperBounds"


class DaugavetBounds(LibraryCandidate):
    task = "OA05"
    project = OPENAI
    ports = (EXACT, DAUGAVET)
    modules = OPENAI.modules[:7]

    def test_all_declarations_and_consumers(self):
        self.check_library(OPENAI.modules[8:-1], 129)
        self.assertEqual(self.record["library"]["modules"][EXACT.module]["count"], 2)
        scalar = "OAI.ExactModuli.half_envelope"
        self.assertEqual(self.record["generated"][UPPER]["supplied"], [scalar])
        self.assertEqual(self.record["library"]["comparisons"][scalar], "separateProof")
        self.assertIn(scalar, self.record["boundary"][OPENAI.targets[0]]["helpers"])

    def test_changed_one_sided_bound(self):
        # The conclusion D ≤ max(0,t-2) changes to D ≤ max(0,t-1).
        # Even this weaker bound cannot be attributed to the same term.
        self.reject_argument(
            UPPER, "oneSided_upper_bound",
            "max_2_5(t) = max_2_1(hSub_2(t, OfNat_ofNat_9))",
            "max_2_5(t) = max_2_1(hSub_2(t, OfNat_ofNat_3))",
            "application type mismatch")

    def test_dropped_infinite_dimension(self):
        premise = "  assume infinite : ¬ FiniteDimensional(ℝ, E)\n"
        source = self.sources[EXACT.module]
        self.assertEqual(source.count(premise), 1)
        dropped = source.replace(premise, "")
        with self.assertRaisesRegex(ValueError, "scope.unknown"):
            EXACT.emit(dropped)
        # A present but insufficient premise must fail during Lean elaboration as well.
        head, claim = dropped.split("theorem exact_main\n")
        self.assertEqual(claim.count("infinite"), 3)
        substitute = head + "theorem exact_main\n" + claim.replace("infinite", "precompact")
        code = EXACT.emit(substitute)["emission"]["code"]
        outcome = wrong_step(self.lean, code, "type mismatch")
        self.assertIn("FiniteDimensional", outcome["error"])
        self.record.setdefault("mutations", []).extend((
            dict(before=premise, after="", source=digest(dropped.encode()), rejected="scope.unknown"),
            dict(before=premise, after="use precompact", source=digest(substitute.encode()), **outcome),
        ))
