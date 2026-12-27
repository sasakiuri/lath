"""RP06 • Rebuild all seven finite-dimensional modules before their consumers."""

from tests.formal_candidate import ANTHROPIC, ISP, check_term
from tests.formal_emission import compile_module
from tests.formal_library import LibraryCandidate, change_statement
from tests.formal_proofs import observe
from tests.qualification_rp05 import MAIN
from tools.formal_projects import digest


SLOTS = "Minimal.Slots"


class FiniteConstruction(LibraryCandidate):
    task = "RP06"
    project = ANTHROPIC
    ports = (MAIN, ISP)
    modules = ANTHROPIC.modules[:7]

    def test_all_declarations_and_consumers(self):
        self.check_library(ANTHROPIC.modules[7:10] + ("Statement",), 274)
        modes = self.record["library"]["comparisons"]
        self.assertEqual(modes["IspMinimal.flagProd._unsafe_rec"], "totalEquation")
        self.assertEqual(modes["IspMinimal.le_of_sq_le"], "separateProof")
        self.assertEqual(self.record["generated"][SLOTS]["supplied"], ["IspMinimal.le_of_sq_le"])

    def test_changed_norm_bound(self):
        self.reject_argument(
            SLOTS, "norm_prj_le",
            "prj_1(K, inst, inst_2, d, t)), OfNat_ofNat_4)",
            "prj_1(K, inst, inst_2, d, t)), OfNat_ofNat{0}(Real, 0, toOfNat0{0}(Real, Real_instZero)))",
            "declaration type mismatch, 'IspMinimal.norm_prj_le'")

    def test_wrong_index(self):
        # Use the first coordinate in the formula for the last one.
        source = self.reject_argument(
            SLOTS, "Vplus_apply", "last_1(d) = last(d)",
            "last_1(d) = OfNat_ofNat{0}(Fin_1(d), 0, Fin_instOfNat(hAdd_1(d, OfNat_ofNat_2), "
            "instNeZeroNatHAdd_1(d, OfNat_ofNat_2, instNeZeroSucc(OfNat_ofNat{0}(Nat, 0, "
            "instOfNatNat(0)))), 0))",
            "declaration type mismatch, 'IspMinimal.Vplus_apply'")

        # Check the very same zero-index term in its proper formula.
        # Stop before later consumers of Vplus_apply, which of course
        # require the original theorem. Compare with Vminus_apply in Core.
        control = change_statement(source, "Vplus_apply", "Vplus(d, K, inst, inst_2)",
                                   "Vminus(d, K, inst, inst_2)")
        control = control[:control.index("\nend", control.index("\ntheorem Vplus_apply as ")) + 5]
        names = self.record["generated"][SLOTS]["targets"]
        first, last = "IspMinimal.Vminus_apply", "IspMinimal.Vplus_apply"
        keep = {*names[:names.index(last)+1], self.scalar[1]["name"]}
        entries = {n: self.library["declarations"][n] for n in keep}
        code, _ = compile_module(self.project, SLOTS, control,
                                 dict(self.library, declarations=entries), self.scalar)
        warnings = tuple(("linter.unusedVariables",
                          f"Variable name `{binder}` is not explicitly referenced.")
                         for binder in ("hb", "h"))
        result = observe(self.lean, code.decode(), (first, last), (SLOTS, self.project.challenge),
                         label="CorrectIndex", warnings=warnings)
        left, right = result["terms"]
        check_term(left, right)
        self.record["indexControl"] = dict(source=digest(control.encode()), emission=digest(code),
                                           evidence=result)
