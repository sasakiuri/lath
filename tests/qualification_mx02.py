"""MX02 • A supplied normal solution and its image under a rectangular matrix."""

import unittest

from tests.formal_finite import numeral, reject_changed
from tests.formal_fit import LOSS, SQUARES, Manuscript, checked, constants, links, projects
from tests.formal_functions import inspect
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT
from tests.qualification_ls01 import EXPECTED as LOSS_NAMES, GAP
from tests.qualification_ls02 import BEST, NUMBERS, SAMPLES, proof, statement
from tests.qualification_mx01 import ACTION, SUM
from tests.qualification_ve01 import IMPORTS as VECTORS
from tests.qualification_ve02 import PROJECTION, arithmetic


CRITERION = ("Rectangular.MatrixAction", "Geometry.Projection", SUM)
COLUMN = ("NormalEquations.Criterion", SUM)
TWO = ("NormalEquations.OneColumn", SUM)
THEORY = ("remainder cost normal minimum actSub shiftRemainder againstZero orthogonalImage "
          "costGap lengthNonnegative minimizes equalCost zeroMovement sameFit unique exactNormal")
SCALAR = ("single oneColumn columnAct columnRemainder columnCost columnProduct singleZero "
          "columnNormal columnMovement columnGap columnMinimum")
EXAMPLE = ("repeatedRow targetOne unitLeft unitRight leftFits rightFits leftNormal rightNormal "
           "leftMinimum rightMinimum distinct notInjective twoMinima")
PREFIX = "NormalEquations."
ACT, TRANSPOSE = "Rectangular.act", "Rectangular.transpose"
MINUS, LENGTH = "Coordinates.minus", "Coordinates.lengthSquared"
REMAINDER, COST, NORMAL, MINIMUM = (PREFIX + s for s in ("remainder", "cost", "normal", "minimum"))
ZERO, ONE, PAIR_SIZE = map(numeral, range(3))


def names(sequence, count):
    return {PREFIX + n: "definition" if i < count else "theorem"
            for i, n in enumerate(sequence.split())}


def family(size):
    return ["forall", ["Fin", size], "Real"]


class NormalSolutions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.loss = Manuscript.read("Fit.LossChange", LOSS)
        cls.criterion = Manuscript.read("NormalEquations.Criterion", CRITERION)
        cls.column = Manuscript.read("NormalEquations.OneColumn", COLUMN)
        cls.example = Manuscript.read("NormalEquations.TwoSolutions", TWO)
        cls.reference, cls.generated = projects(
            cls, Manuscript.read("Sample.Squares", SQUARES), cls.loss,
            Manuscript.read("Fit.BestSlope", BEST), Manuscript.read("Coordinates.Vectors", VECTORS),
            Manuscript.read("Geometry.Projection", PROJECTION),
            Manuscript.read("Rectangular.MatrixAction", ACTION),
            cls.criterion, cls.column, cls.example)
        arithmetic(cls, "SampleArithmetic", NUMBERS)
        data = Manuscript.read("Observed.FitExamples", SAMPLES)
        cls.reference.build(data.name, data.reference)
        cls.generated.build(data.name, data.recovered)

    def test_normal_criterion(self):
        rows = checked(self, names(THEORY, 4), self.reference, self.generated, self.criterion)

        def term(name, count):
            return proof(rows[PREFIX + name], count)

        def claim(name):
            return statement(rows[PREFIX + name], 5)

        self.assertEqual(term("remainder", 5), [MINUS, 4, 1, [ACT, 4, 3, 2, 0]])
        self.assertEqual(term("cost", 5), [LENGTH, 4, [REMAINDER, 4, 3, 2, 1, 0]])
        self.assertEqual(term("normal", 5), [
            "Eq", [ACT, 3, 4, [TRANSPOSE, 4, 3, 2], [REMAINDER, 4, 3, 2, 1, 0]],
            ["Coordinates.zeros", 3]])
        self.assertEqual(term("minimum", 5), [
            "forall", family(3), ["LE.le", [COST, 5, 4, 3, 2, 1], [COST, 5, 4, 3, 2, 0]]])
        supplied = [NORMAL, 4, 3, 2, 1, 0]
        residual = [REMAINDER, 6, 5, 4, 3, 2]
        movement = [ACT, 6, 5, 4, [MINUS, 5, 0, 2]]
        self.assertEqual(claim("orthogonalImage"), ["forall", supplied, [
            "forall", family(4), ["Geometry.perpendicular", 6, residual, [ACT, 6, 5, 4, 0]]]])
        _, transpose, zero, finish = links(term("orthogonalImage", 7))
        self.assertEqual(transpose, ["Rectangular.transposeDot", 6, 5, 4, 0, residual])
        self.assertEqual(zero, ["congrArg", ["lambda", family(5), ["Coordinates.dot", 6, 1, 0]], 1])
        self.assertEqual(finish, [PREFIX + "againstZero", 5, 0])
        self.assertEqual(claim("costGap"), ["forall", supplied, ["forall", family(4), [
            "Eq", ["HSub.hSub", [COST, 6, 5, 4, 3, 0], [COST, 6, 5, 4, 3, 2]], [LENGTH, 6, movement]]]])
        _, shift, split = term("costGap", 7)[-1]
        self.assertEqual(shift[-1], [PREFIX + "shiftRemainder", 6, 5, 4, 3, 0, 2])
        self.assertEqual(split, ["Geometry.orthogonalDifference", 6, residual, movement,
                                 [PREFIX + "orthogonalImage", 6, 5, 4, 3, 2, 1, movement[-1]]])
        self.assertEqual(claim("minimizes"), ["forall", supplied, [MINIMUM, 5, 4, 3, 2, 1]])
        self.assertEqual(term("minimizes", 7)[-1], [
            "le_of_le_of_eq", [PREFIX + "lengthNonnegative", 6, movement],
            ["Eq.symm", [PREFIX + "costGap", 6, 5, 4, 3, 2, 1, 0]]])
        self.assertEqual(claim("exactNormal"), [
            "forall", ["Eq", [ACT, 4, 3, 2, 0], 1], [NORMAL, 5, 4, 3, 2, 1]])
        self.assertEqual(claim("sameFit"), ["forall", supplied, ["forall", family(4), [
            "forall", [MINIMUM, 6, 5, 4, 3, 0], ["Eq", [ACT, 7, 6, 5, 1], [ACT, 7, 6, 5, 3]]]]])
        self.assertTrue({"Sample.zeroEntry", PREFIX + "actSub", PREFIX + "zeroMovement"}
                        <= constants(rows[PREFIX + "sameFit"]))
        self.assertEqual(claim("unique"), ["forall", supplied, [
            "forall", ["Function.Injective", [ACT, 5, 4, 3]], [
                "forall", family(5), ["forall", [MINIMUM, 7, 6, 5, 4, 0], ["Eq", 1, 4]]]]])
        self.assertEqual(term("unique", 9), [2, [PREFIX + "sameFit", 8, 7, 6, 5, 4, 3, 1, 0]])
        uses = set().union(*(constants(row) for row in rows.values()))
        self.assertFalse({n for n in uses if n.startswith(("Fit.", "HDiv."))})
        print("  normality implies minimality and a common fitted vector, injectivity recovers u")

    def test_one_column(self):
        rows = checked(self, names(SCALAR, 2), self.reference, self.generated, self.column)
        self.assertEqual(proof(rows[PREFIX + "single"], 1), ["lambda", ["Fin", ONE], 1])
        self.assertEqual(proof(rows[PREFIX + "oneColumn"], 2),
                         ["lambda", ["Fin", 1], ["lambda", ["Fin", ONE], [2, 1]]])
        column = [3, ONE, [PREFIX + "oneColumn", 3, 2], 1, [PREFIX + "single", 0]]
        self.assertEqual(statement(rows[PREFIX + "columnNormal"], 4), [
            "Iff", [NORMAL, *column], ["Eq", ["HMul.hMul", 0, ["Sample.energy", 3, 2]],
                                       ["Fit.cross", 3, 2, 1]]])
        self.assertEqual(statement(rows[PREFIX + "columnMinimum"], 4),
                         ["Iff", [MINIMUM, *column], ["Fit.optimal", 3, 2, 1, 0]])
        gap = rows[PREFIX + "columnGap"]
        self.assertEqual(statement(gap, 5), GAP)
        self.assertEqual(proof(gap, 6)[-1], ["Eq.trans", [
            PREFIX + "costGap", 5, ONE, [PREFIX + "oneColumn", 5, 4], 3, [PREFIX + "single", 1],
            ["Iff.mpr", [PREFIX + "columnNormal", 5, 4, 3, 1], 0], [PREFIX + "single", 2]],
            [PREFIX + "columnMovement", 5, 4, 2, 1]])
        earlier = inspect(self.loss.emitted, LOSS_NAMES, (), environment=self.generated.env)["Fit.gap"]
        self.assertEqual(summarize(gap)["type"], summarize(earlier)["type"])
        self.assertNotEqual(summarize(gap)["body"], summarize(earlier)["body"])
        self.assertNotIn("Fit.gap", set().union(*(constants(row) for row in rows.values())))
        print("  recovered the scalar equation, optimum and LS01 gap via the matrix gap")

    def test_two_minima(self):
        rows = checked(self, names(EXAMPLE, 4), self.reference, self.generated, self.example)
        matrix, target, left, right = (PREFIX + n for n in EXAMPLE.split()[:4])
        self.assertEqual(statement(rows[matrix]), ["forall", ["Fin", ONE], family(PAIR_SIZE)])
        self.assertEqual(proof(rows[matrix]), ["lambda", ["Fin", ONE], ["Coordinates.pair", ONE, ONE]])
        self.assertEqual(proof(rows[target]), [PREFIX + "single", ONE])
        self.assertEqual(proof(rows[left]), ["Coordinates.pair", ONE, ZERO])
        self.assertEqual(proof(rows[right]), ["Coordinates.pair", ZERO, ONE])
        data = [ONE, PAIR_SIZE, matrix, target]
        for side, u in (("left", left), ("right", right)):
            base = PREFIX + side
            self.assertEqual(statement(rows[base + "Fits"]), ["Eq", [ACT, *data[:-1], u], target])
            self.assertEqual(statement(rows[base + "Normal"]), [NORMAL, *data, u])
            self.assertEqual(proof(rows[base + "Normal"]), [PREFIX + "exactNormal", *data, u, base + "Fits"])
            self.assertEqual(proof(rows[base + "Minimum"]), [PREFIX + "minimizes", *data, u, base + "Normal"])
        self.assertEqual(statement(rows[PREFIX + "notInjective"]),
                         ["Not", ["Function.Injective", [ACT, *data[:-1]]]])
        self.assertEqual(statement(rows[PREFIX + "twoMinima"]), [
            "And", ["Ne", left, right], ["And", [MINIMUM, *data, left], [MINIMUM, *data, right]]])
        self.assertIn("one_ne_zero", constants(rows[PREFIX + "distinct"]))
        print("  [1 1] sends (1,0) and (0,1) to 1 with distinct coefficients and two minima")

    def test_mathlib_and_examples(self):
        source = (ROOT / "tests/formal/NormalComparison.lean").read_text(encoding="utf-8")
        uses = {
            "equation": "Iff.rfl", "objective": "rfl", "byNormal": PREFIX + "minimizes",
            "byInjective": PREFIX + "unique", "byGap": PREFIX + "costGap",
            "noData": PREFIX + "exactNormal", "noParameters": "Coordinates.sameEmpty",
            "observedNormal": "Observed.normalTwo", "observedMinimum": "Observed.minimumTwo",
            "observedInjective": "Fin.sum_univ_one", "observedUnique": PREFIX + "unique",
        }
        targets = {"NormalComparison." + name: "theorem" for name in uses}
        ref, gen = (inspect(source, targets, (), environment=p.env)
                    for p in (self.reference, self.generated))
        for name, required in uses.items():
            full = "NormalComparison." + name
            self.assertEqual(summarize(ref[full]), summarize(gen[full]), full)
            self.assertIn(required, constants(gen[full]))
            print("  compared", name, "via", required)

    def test_changed_conditions(self):
        reject_changed(self, self.criterion.text, self.generated.env, [
            ("value minus(m, b, act(m, n, A, u))", "value minus(m, act(m, n, A, u), b)", "remainder m"),
            ("remainder(m, n, A, b, u)) = zeros(n)", "remainder(m, n, A, b, u)) = u", "zeros n"),
            ("cost(m, n, A, b, u) ≤ cost(m, n, A, b, v)",
             "cost(m, n, A, b, v) ≤ cost(m, n, A, b, u)", "cost m n"),
            ("= lengthSquared(m, act(m, n, A, minus(n, v, u)))",
             "= lengthSquared(m, act(m, n, A, v))", "lengthSquared m"),
            ("assume hinj : injective(act(m, n, A))",
             "assume hinj : normal(m, n, A, b, u)", "function expected"),
            ("by hinj(sameFit(m, n, A, b, u, hu, v, hv))",
             "by sameFit(m, n, A, b, u, hu, v, hv)", "v = u"),
        ], library=CRITERION)
        reject_changed(self, self.column.text, self.generated.env, [
            ("value i ↦ _ ↦ x(i)", "value i ↦ _ ↦ x(i) + 1", "oneColumn n x"),
            ("↔ a * energy(n, x) = cross(n, x, y)",
             "↔ a * energy(n, y) = cross(n, x, y)", "Sample.energy n"),
            ("loss(n, x, y, t) - loss(n, x, y, a)", "loss(n, x, y, a) - loss(n, x, y, t)", "Fit.loss"),
        ], library=COLUMN)
        reject_changed(self, self.example.text, self.generated.env, [
            ("value _ ↦ pair(1, 1)", "value _ ↦ pair(1, 0)", "repeatedRow"),
            ("value single(1)", "value single(0)", "targetOne"),
            ("value pair(0, 1)", "value pair(1, 0)", "unitRight"),
            ("unitRight, rightNormal)", "unitRight, leftNormal)", "unitRight"),
        ], library=TWO)
