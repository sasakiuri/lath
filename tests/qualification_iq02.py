"""IQ02 • Every summand witnesses a lower bound on the energy."""

from hashlib import sha256
import unittest

from tests.formal_finite import endpoints, numeral, reject_changed, total
from tests.formal_functions import mathlib_environment, preview
from tests.formal_reference import ROOT
from tests.qualification_editor import channel
from tests.qualification_h02 import packet, span
from tests.qualification_st01 import after


EXAMPLE = ROOT / "docs/milestones/Squares.lath"
LIBRARY = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Algebra.Order.BigOperators.Group.Finset")
NAMES = ("energy nonnegative squareBound zeroSummand zeroEntry allZero zeroIff positiveAt "
         "firstNonzero positiveOfSome someOfPositive positiveIff emptyEnergy singleton pulse "
         "pulseStart pulseEnd pulsePositive zeroRow lengthDoesNotSuffice").split()
EXPECTED = {"Sample." + n: "definition" if n in ("energy", "pulse") else "theorem"
            for n in NAMES}
ZERO, ONE, TWO, THREE = map(numeral, range(4))


def square(base):
    return ["HPow.hPow", base, TWO]


def energy(n, x):
    return ["Sample.energy", n, x]


def index(n):
    return ["Fin.mk", n, ["of_decide_eq_true", ["rfl"]]]


class Squares(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = EXAMPLE.read_text(encoding="utf-8")
        cls.env = mathlib_environment()

    def test_checked_characterizations(self):
        reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")
        rows = endpoints(self, self.source, reference, EXPECTED, self.env, library=LIBRARY)

        def goal(name, count):
            return after(rows["Sample." + name]["typeExpr"], count, "forall")

        def proof(name, count):
            return after(rows["Sample." + name]["bodyExpr"], count, "lambda")

        # Bare integers refer to binders. The index varies over the same
        # Fin n in both the summand and the quantifier on the right.
        self.assertEqual(proof("energy", 2), total(1, square([1, 0])))
        self.assertEqual(goal("nonnegative", 2), ["LE.le", ZERO, energy(1, 0)])
        self.assertEqual(proof("nonnegative", 2)[0], "Finset.sum_nonneg")
        self.assertEqual(goal("squareBound", 3), ["LE.le", square([1, 0]), energy(2, 1)])
        self.assertEqual(proof("squareBound", 3), [
            "Finset.single_le_sum", ["lambda", ["Fin", 2],
                                     ["lambda", ["Membership.mem", ["Finset.univ"], 0],
                                      ["sq_nonneg", [3, 1]]]], ["Finset.mem_univ", 0]])
        self.assertEqual(proof("zeroSummand", 4), [
            "le_antisymm", ["le_trans", ["Sample.squareBound", 3, 2, 0], ["le_of_eq", 1]],
            ["sq_nonneg", [2, 0]]])
        self.assertEqual(proof("zeroEntry", 4), [
            "Iff.mp", ["sq_eq_zero_iff"], ["Sample.zeroSummand", 3, 2, 1, 0]])
        self.assertEqual(proof("allZero", 3)[0], "Finset.sum_eq_zero")
        self.assertEqual(goal("zeroIff", 2), [
            "Iff", ["Eq", energy(1, 0), ZERO], ["forall", ["Fin", 1], ["Eq", [1, 0], ZERO]]])
        self.assertEqual(proof("zeroIff", 2), [
            "Iff.intro", ["Sample.zeroEntry", 1, 0], ["Sample.allZero", 1, 0]])
        print("  each square lies between 0 and the total, with both directions checked")

        self.assertEqual(proof("positiveAt", 4), [
            "lt_of_lt_of_le", ["sq_pos_of_ne_zero", 0], ["Sample.squareBound", 3, 2, 1]])
        first = ["And", ["Ne", [2, 0], ZERO],
                 ["forall", ["Fin", 3], ["forall", ["Ne", [3, 0], ZERO],
                                          ["Not", ["LT.lt", 1, 2]]]]]
        self.assertEqual(goal("firstNonzero", 3), ["Exists", ["lambda", ["Fin", 2], first]])
        self.assertEqual(proof("firstNonzero", 3), [
            "WellFounded.has_min", ["wellFounded_lt"],
            ["lambda", ["Fin", 2], ["Ne", [2, 0], ZERO]], 0])
        self.assertEqual(proof("positiveOfSome", 3), [
            "Exists.casesOn", ["Sample.firstNonzero", 2, 1, 0],
            ["lambda", ["Fin", 2], ["lambda", first, ["Sample.positiveAt", 4, 3, 1,
                                                      ["And.left", 0]]]]])
        self.assertEqual(goal("positiveIff", 2), [
            "Iff", ["LT.lt", ZERO, energy(1, 0)],
            ["Exists", ["lambda", ["Fin", 1], ["Ne", [1, 0], ZERO]]]])
        self.assertEqual(proof("positiveIff", 2), [
            "Iff.intro", ["Sample.someOfPositive", 1, 0], ["Sample.positiveOfSome", 1, 0]])
        print("  the least nonzero coordinate gives a strictly positive lower bound")

        self.assertEqual(goal("emptyEnergy", 1), ["Eq", energy(ZERO, 0), ZERO])
        self.assertEqual(goal("singleton", 1), ["Eq", energy(ONE, 0), square([0, index(ZERO)])])
        pulse = "Sample.pulse"
        self.assertEqual(proof("pulse", 0), [
            "Matrix.vecCons", ZERO, ["Matrix.vecCons", ONE,
                                     ["Matrix.vecCons", ZERO, ["Matrix.vecEmpty"]]]])
        for name, i in (("pulseStart", ZERO), ("pulseEnd", TWO)):
            self.assertEqual(goal(name, 0), ["Eq", [pulse, index(i)], ZERO])
        self.assertEqual(goal("pulsePositive", 0), ["LT.lt", ZERO, energy(THREE, pulse)])
        self.assertEqual(proof("pulsePositive", 0), [
            "Sample.positiveAt", THREE, pulse,
            ["Fin.mk", ONE, ["of_decide_eq_true", ["Eq.refl", "Bool.true"]]], ["one_ne_zero"]])
        row = ["Function.const", ["Fin", ONE], ZERO]
        self.assertEqual(goal("zeroRow", 0), ["Eq", energy(ONE, row), ZERO])
        universal = ["forall", "Nat", ["forall", ["LT.lt", ZERO, 0],
                                       ["forall", ["forall", ["Fin", 1], "Real"],
                                        ["LT.lt", ZERO, energy(2, 0)]]]]
        self.assertEqual(goal("lengthDoesNotSuffice", 0), ["Not", universal])
        self.assertEqual(proof("lengthDoesNotSuffice", 0), [
            "lambda", universal, ["ne_of_gt", [0, ONE, ["zero_lt_one"], row], "Sample.zeroRow"]])
        print("  [] and [0] give zero, [0, 1, 0] is positive at index 1")

    def test_changed_premises(self):
        reject_changed(self, self.source, self.env, (
            ("0 ≤ energy(n, x)", "0 < energy(n, x)", "0 < energy n x"),
            ("assume hj : x(j) ≠ 0", "assume hj : 0 < n", "0 < n"),
            ("positiveAt(3, pulse, position(1", "positiveAt(3, pulse, position(0", "pulse ⟨0,"),
            ("¬ i < j", "¬ j < i", "j < i"),
            ("show energy(0, x) = 0", "show 0 < energy(0, x)", "0 < energy 0 x"),
        ), library=LIBRARY)

    def test_invalid_squares(self):
        for old, new, code in [
            ("x(i) ^ 2", "x(i) ^ 3", "square.exponent"),
            ("x(i) ^ 2", "x(i) ^ 2 ^ 2", "square.grouping"),
            ("x[0]", "x[1]", "index.outOfRange"),
            ("_ ↦ reflexive(0)", "_ ↦ missing", "scope.unknown"),
        ]:
            changed = self.source.replace(old, new, 1)
            self.assertNotEqual(changed, self.source)
            [issue] = preview(changed, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], code)
            start, end = issue["span"]
            if code.startswith("square."):
                token = "3" if code == "square.exponent" else "^ 2"
                self.assertEqual(changed.encode()[start:end].decode(), token)
                self.assertEqual(end, changed.encode().index(new.encode()) + len(new.encode()))
            print("  rejected", new, code, issue["span"])

    def test_operator_hovers(self):
        uri = "file:///Squares.lath"
        source = ("-- 𝕀\n" + self.source).replace("\n", "\r\n")
        left, right = "energy(n, x) = 0", "∀ j : Fin(n), x(j) = 0"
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
                ("^ 2", "Square of x(i)"),
                ("↔", f"Forward   ({left}) → ({right})\nBackward  ({right}) → ({left})"),
            ], 2):
                region = span(source, label)
                send(packet("textDocument/hover", number, textDocument=dict(uri=uri),
                            position=region["start"]))
                reply = get()
                self.assertEqual(reply["id"], number)
                view = reply["result"]
                self.assertEqual(view["range"], region)
                self.assertEqual(view["contents"]["value"], meaning)
                self.assertEqual(view["data"]["revision"], sha256(source.encode()).hexdigest())
                self.assertEqual(view["data"]["snapshot"], published["snapshot"])
                self.assertFalse(view["data"]["verified"])
                print("  operator", label, region, repr(meaning))
            send(packet("shutdown", 4))
            self.assertIsNone(get()["result"])
            send(packet("exit"))
