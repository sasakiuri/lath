"""RP07 • Rebuild the tower, compatible embeddings and invariant-subspace argument."""

from tests.formal_candidate import ANTHROPIC, ISP
from tests.formal_library import LibraryCandidate
from tests.qualification_rp05 import MAIN
from tools.formal_projects import digest


class TowerConstruction(LibraryCandidate):
    task = "RP07"
    project = ANTHROPIC
    ports = (MAIN, ISP)
    modules = ANTHROPIC.modules[:10]

    def test_all_declarations_and_consumers(self):
        self.check_library(("Statement",), 586)
        modes = self.record["library"]["comparisons"]
        for family in ("Tower", "Level", "Link", "IsEmbed", "Tower.IsLimit"):
            for suffix in ("", ".mk", ".rec"):
                self.assertEqual(modes["IspMinimal." + family + suffix], "identical")
        for name in ("Tower.up", "Tower.Vs", "Tower.Cop", "levelSeq"):
            self.assertEqual(modes["IspMinimal." + name], "identical")
            self.assertEqual(modes["IspMinimal." + name + "._unsafe_rec"], "totalEquation")
        for name in ("Tower.splitting", "Level.exists_next", "exists_tower", "exists_embed",
                     "Tower.exists_limit_op", "Tower.proj_tendsto", "Tower.no_invariant_subspace"):
            self.assertEqual(modes["IspMinimal." + name], "identical")

    def test_missing_limit_estimate(self):
        # Keep the embedding and the contraction. Drop the premise bounding
        # the difference of T (J n v) and J n (Tₙ v) by 2 τ(n + 1) ‖v‖.
        self.reject_argument(
            "Minimal.Limit", "isLimit_of_inter",
            "∀ (hi : condition_3(term, H, inst, inst_2, J, T_9)), ", "",
            "declaration type mismatch, 'IspMinimal.Tower.isLimit_of_inter'")

    def test_unavailable_tower_field(self):
        source = self.sources[MAIN.module]
        binding = "use IspMinimal.Tower.rank_lt as rankGrowth\n"
        self.assertEqual(source.count(binding), 1)
        missing = source.replace(binding, "")
        with self.assertRaisesRegex(ValueError, "scope.unknown"):
            MAIN.emit(missing)
        self.record.setdefault("mutations", []).append(
            dict(before=binding, after="", source=digest(missing.encode()), rejected="scope.unknown"))
        # The local alias is in scope again but the imported field does not exist.
        field = "IspMinimal.Tower.missing_rank_lt"
        self.reject_step(MAIN, "IspMinimal.Tower.rank_lt", field, f"Unknown constant `{field}`")
