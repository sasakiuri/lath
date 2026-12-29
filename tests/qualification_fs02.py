"""FS02 • Natural induction, sum laws and an actual permutation of the indices."""

from hashlib import sha256
import unittest

from tests.formal_audit import explicit_tree
from tests.formal_finite import endpoints, numeral, reject_changed, total
from tests.formal_functions import inspect, mathlib_environment, preview
from tests.formal_reference import ROOT
from tests.qualification_editor import channel
from tests.qualification_h02 import packet, span
from tests.qualification_st01 import after


EXAMPLE = ROOT / "docs/milestones/SumLaws.lath"
DUPLICATE = ROOT / "tests/formal/RepeatedIndex.lean"
NAMES = ("splitLast addSums subtractSums extract nextSquare sumOdds emptyOdds rearrangement "
         "reverseThree xs ys reversesPositions reversedEnergy reversedCross").split()
EXPECTED = {"Indexed." + name: "definition" if name in ("reverseThree", "xs", "ys") else "theorem"
            for name in NAMES}
ADD, MUL = "HAdd.hAdd", "HMul.hMul"


class SumLaws(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = EXAMPLE.read_text(encoding="utf-8")
        cls.env = mathlib_environment()

    def test_checked_identities(self):
        reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")
        rows = endpoints(self, self.source, reference, EXPECTED, self.env)

        def goal(name, count):
            return after(rows["Indexed." + name]["typeExpr"], count, "forall")

        def proof(name, count):
            return after(rows["Indexed." + name]["bodyExpr"], count, "lambda")

        # Each number outside a literal is a bound-variable distance.
        zero, one, two, three, six = map(numeral, [0, 1, 2, 3, 6])
        odd = [ADD, [MUL, two, ["Fin.val", 0]], one]
        statement = ["Eq", total(0, odd), [MUL, 0, 0]]
        self.assertEqual(goal("sumOdds", 1), statement)
        self.assertEqual(goal("emptyOdds", 0), ["Eq", total(zero, odd), zero])
        self.assertEqual(proof("emptyOdds", 0), ["Indexed.sumOdds", zero])
        self.assertEqual(goal("splitLast", 2), [
            "Eq", total([ADD, 1, one], [1, 0]),
            [ADD, total(1, [1, ["Fin.castSucc", 0]]), [0, ["Fin.last", 1]]]])
        self.assertEqual(proof("splitLast", 2), ["Fin.sum_univ_castSucc", 0])
        split = ["Indexed.splitLast", 1, ["lambda", ["Fin", [ADD, 1, one]], odd]]
        use_prior = ["congrArg", ["lambda", "Nat", [ADD, 0, [ADD, [MUL, two, 2], one]]], 0]
        step = ["Trans.trans", ["Trans.trans", split, use_prior], ["Indexed.nextSquare", 1]]
        self.assertEqual(proof("sumOdds", 1), [
            "Nat.rec", ["Fin.sum_univ_zero", ["lambda", ["Fin", zero], odd]],
            ["lambda", "Nat", ["lambda", statement, step]], 0])
        self.assertEqual(goal("nextSquare", 1), [
            "Eq", [ADD, [MUL, 0, 0], [ADD, [MUL, two, 0], one]],
            [MUL, [ADD, 0, one], [ADD, 0, one]]])
        for name, op, law in [("addSums", ADD, "Finset.sum_add_distrib"),
                              ("subtractSums", "HSub.hSub", "Finset.sum_sub_distrib")]:
            self.assertEqual(goal(name, 3), [
                "Eq", total(2, [op, [2, 0], [1, 0]]), [op, total(2, [2, 0]), total(2, [1, 0])]])
            self.assertEqual(proof(name, 3), [law])
        self.assertEqual(goal("extract", 3),
                         ["Eq", total(2, [MUL, 2, [1, 0]]), [MUL, 1, total(2, [1, 0])]])
        self.assertEqual(proof("extract", 3),
                         ["Eq.symm", ["Finset.mul_sum", ["Finset.univ"], 0, 1]])
        self.assertEqual(goal("rearrangement", 4), ["Eq", total(3, [1, [3, 0]]), total(3, [1, 0])])
        self.assertEqual(proof("rearrangement", 4), ["Equiv.sum_comp", ["Equiv.ofBijective", 2, 1], 0])
        order = "Indexed.reverseThree"
        self.assertEqual(proof("reverseThree", 0), ["Fin.rev"])
        self.assertEqual(goal("reversesPositions", 0), ["Function.Bijective", order])
        self.assertEqual(proof("reversesPositions", 0),
                         ["Function.Involutive.bijective", ["Fin.rev_involutive"]])
        for name, col in [("reversedEnergy", "Indexed.xs"), ("reversedCross", "Indexed.ys")]:
            self.assertEqual(goal(name, 0), ["Eq", total(three, [MUL, ["Indexed.xs", [order, 0]],
                                                       [col, [order, 0]]]), six])
            function = ["lambda", ["Fin", three], [MUL, ["Indexed.xs", 0], [col, 0]]]
            self.assertEqual(proof(name, 0), [
                "Trans.trans", ["Indexed.rearrangement", three, order, "Indexed.reversesPositions",
                                function], ["Fin.sum_univ_three", function]])
        print("  induction on the length, including zero, split, add, subtract, extract and reverse")
        print("  position order [2, 1, 0] preserves both totals at 6")

    def test_repeated_position(self):
        names = ("xs", "ys", "repeatEnd", "missingBijection", "sameEnergy", "sameCross")
        expected = {"RepeatedIndex." + n: "definition" if i < 3 else "theorem"
                    for i, n in enumerate(names)}
        rows = inspect(DUPLICATE.read_text(encoding="utf-8"), expected, (), environment=self.env)
        missing = rows["RepeatedIndex.missingBijection"]["typeExpr"]
        self.assertEqual(explicit_tree(missing),
                         ["Not", ["Function.Bijective", "RepeatedIndex.repeatEnd"]])
        for name in ("sameEnergy", "sameCross"):
            ty = explicit_tree(rows["RepeatedIndex." + name]["typeExpr"])
            self.assertEqual(ty[0], "Eq")
            self.assertEqual(ty[-1], numeral(6))
            self.assertEqual(ty[1][0], "Finset.sum")
        print("  [2, 1, 2] has both totals 6 but is not bijective")
        reject_changed(self, self.source, self.env, (
            ("value reversePosition",
             "value cons(last(2), cons(includeEarlier(last(1)), cons(last(2), empty)))",
             "Function.Involutive reverseThree"),
            ("rearrangement(3, reverseThree, reversesPositions",
             "rearrangement(3, reverseThree, reverseTwice", "Function.Bijective reverseThree"),
        ))

    def test_changed_cases(self):
        for old, new, code in [
            ("case successor k prior", "case successor k k", "scope.duplicate"),
            ("by sumEmpty(i ↦ 2 * position(i) + 1)", "by prior", "scope.unknown"),
            ("by nextSquare(k)", "by nextSquare(n)", "scope.unknown"),
            ("induction n", "induction nextSquare", "proof.induction"),
        ]:
            changed = self.source.replace(old, new, 1)
            self.assertNotEqual(changed, self.source)
            [issue] = preview(changed, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], code)
            print("  rejected", new, code, issue["span"])
        reject_changed(self, self.source, self.env, (
            ("by sumEmpty(i ↦ 2 * position(i) + 1)", "by sumThree(i ↦ 2 * position(i) + 1)",
             "Fin Nat.zero"),
            ("2 * position(i) + 1) = n * n", "2 * position(i) + 2) = n * n", "2 * ↑i + 2"),
            ("+ (2 * k + 1) by splitLast", "+ (2 * k) by splitLast", "+ 2 * k : Prop"),
            ("= (∑ i < n, f(i)) - (∑ i < n, g(i))", "= (∑ i < n, g(i)) - (∑ i < n, f(i))",
             "SubtractionCommMonoid"),
            ("by reverse(multiplySum(allPositions, f, a))",
             "by reverse(multiplySum(allPositions, f, a + 1))", "(a + 1) *"),
        ))

    def test_branch_hovers(self):
        uri = "file:///SumLaws.lath"
        source = ("-- 𝕀\n" + self.source).replace("\n", "\r\n")
        with channel(self, "lsp") as (send, get):
            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            for phase in ("unchecked", "checking", "rejected"):
                self.assertEqual(get()["params"]["state"], phase)
            published = get()["params"]
            self.assertEqual([d["code"] for d in published["diagnostics"]], ["module.environment"])
            for number, (label, meaning) in enumerate([
                ("induction n", "Natural number induction on n\nBase case and successor step"),
                ("case zero", "Base case\nProve the claim for n = 0"),
                ("case successor k prior",
                 "Induction step\nprior assumes the claim for n = k\nProve it for n = k + 1"),
            ], 2):
                region = span(source, label)
                send(packet("textDocument/hover", number, textDocument=dict(uri=uri),
                            position=region["start"]))
                reply = get()
                self.assertEqual(reply["id"], number)
                view = reply["result"]
                self.assertEqual(view["range"], region)
                self.assertEqual(view["contents"]["value"], meaning)
                self.assertEqual(view["data"]["induction"]["principle"], "Nat.rec")
                self.assertEqual(view["data"]["revision"], sha256(source.encode()).hexdigest())
                self.assertEqual(view["data"]["snapshot"], published["snapshot"])
                self.assertFalse(view["data"]["verified"])
                print("  branch", label, region, repr(meaning))
            send(packet("shutdown", 5))
            self.assertIsNone(get()["result"])
            send(packet("exit"))
