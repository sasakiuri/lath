"""VE02 • Projections and the loss gap from orthogonal differences."""

import json
import subprocess
import unittest

from tests.formal_audit import encode
from tests.formal_finite import numeral, reject_changed
from tests.formal_fit import (LOSS, SQUARES, Manuscript, checked, constants, links, normalized,
                              projects)
from tests.formal_functions import inspect
from tests.formal_polynomials import audit_links
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT
from tests.formal_scalars import EXAMPLES, PREVIEW, command
from tests.qualification_ls01 import EXPECTED as LOSS_NAMES, GAP
from tests.qualification_ls02 import BEST, NUMBERS, SAMPLES, proof, statement
from tests.qualification_ve01 import IMPORTS as VECTORS
from tests.qualification_w01 import replay


PROJECTION = ("Coordinates.Vectors", "Fit.BestSlope", "Mathlib.Data.Fin.Basic")
PAIR = ("Geometry.Projection", "Observed.FitExamples", "ProjectionArithmetic",
        "Mathlib.Data.Fin.Basic")
THEORY = ("residual perpendicular lossLength dotResidual normalIff shift orthogonalDifference "
          "lengthScale scaledPerpendicular lossSum geometricGap optimalNormal optimalIff zeroFit "
          "uniqueFit uniqueResidual hasProjection positiveOfUnique uniqueCoefficientIff").split()
EXAMPLE = ("fiveNonzero subtractFraction remainderTwo firstCoordinate secondCoordinate cancelPair "
           "optimalPair perpendicularPair pairGap arbitraryCoefficient differentCoefficients "
           "emptyResidual remainderTwo._proof_1 remainderTwo._proof_2").split()
SCALAR = ["firstNumerator", "secondNumerator", "cancelNumerators"]
ADD, SUB, MUL, DIV, POW = "HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HDiv.hDiv", "HPow.hPow"
DOT, SCALE, NORM = "Coordinates.dot", "Coordinates.scale", "Sample.energy"
RES, PERP, OPT = "Geometry.residual", "Geometry.perpendicular", "Fit.optimal"
ZERO, ONE, TWO, THREE, FOUR, FIVE, SIX = map(numeral, range(7))
ORTHOGONAL = [PERP, 3, 2, [RES, 3, 2, 1, 0]]
PERP_GAP = ["forall", [PERP, 4, 3, [RES, 4, 3, 2, 0]], GAP[-1]]


def expected(names):
    definitions = {"residual", "perpendicular", "remainderTwo"}
    return {"Geometry." + n: "definition" if n in definitions else "theorem" for n in names}


def two_minima(conclusion):
    return ["forall", [OPT, 4, 3, 2, 1], ["forall", [OPT, 5, 4, 3, 1], conclusion]]


def arithmetic(cls, module, names):
    data = normalized(module, names)
    lean = (EXAMPLES / (module + ".lean")).read_text(encoding="utf-8")
    cls.reference.build(module, lean)
    cls.generated.build(module, data["emission"]["code"])
    return data, lean


class Projection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.loss = Manuscript.read("Fit.LossChange", LOSS)
        cls.geometry = Manuscript.read("Geometry.Projection", PROJECTION)
        cls.example = Manuscript.read("Geometry.ProjectedPair", PAIR)
        cls.reference, cls.generated = projects(
            cls, Manuscript.read("Sample.Squares", SQUARES), cls.loss,
            Manuscript.read("Fit.BestSlope", BEST), Manuscript.read("Coordinates.Vectors", VECTORS),
            cls.geometry)
        arithmetic(cls, "SampleArithmetic", NUMBERS)
        observations = Manuscript.read("Observed.FitExamples", SAMPLES)
        cls.reference.build(observations.name, observations.reference)
        cls.generated.build(observations.name, observations.recovered)
        cls.numeric, cls.lean = arithmetic(cls, "ProjectionArithmetic", SCALAR)

    def test_arithmetic(self):
        names = dict.fromkeys(SCALAR, "theorem")
        original = inspect(self.lean, names, (), environment=self.reference.env)
        output = self.numeric["emission"]["code"]
        derived = inspect(output, names, (), environment=self.generated.env)
        for name, trace in zip(SCALAR, self.numeric["derivations"], strict=True):
            a, b = summarize(original[name]), summarize(derived[name])
            for key in ("name", "levelParams", "type", "statement", "axioms"):
                self.assertEqual(a[key], b[key], (name, key))
            audit_links(self, trace, "ℝ", {})
            self.assertIn(trace["links"][-1]["term"], output)
            print("  numerator", name, len(trace["links"]), "links", trace["work"], "work")
        path = EXAMPLES / "ProjectionArithmetic.lath"
        restored = replay(path)
        self.assertEqual((restored["status"], restored["class"], restored["verified"]),
                         ("converted", "natural", True))
        self.assertEqual(restored["source"], path.read_text(encoding="utf-8"))
        self.assertFalse(restored["dependsOnRetainedSource"])
        self.assertEqual(restored["fidelity"]["proofStructure"], "checked")
        self.assertEqual(restored["reconstructed"].count("by algebraic normalization"), len(SCALAR))
        self.assertNotIn("by Lean", restored["reconstructed"])
        self.assertEqual([n["name"] for n in
                          restored["import"]["evidence"]["result"]["declarations"]], SCALAR)

    def test_geometric_argument(self):
        rows = checked(self, expected(THEORY), self.reference, self.generated, self.geometry)

        def claim(name, skip):
            return statement(rows["Geometry." + name], skip)

        def term(name, skip):
            return proof(rows["Geometry." + name], skip)

        self.assertEqual(claim("residual", 4), ["forall", ["Fin", 3], "Real"])
        self.assertEqual(term("residual", 4), ["Coordinates.minus", 3, 1, [SCALE, 3, 0, 2]])
        self.assertEqual(term("perpendicular", 3), ["Eq", [DOT, 2, 1, 0], ZERO])
        self.assertEqual(claim("normalIff", 4), [
            "Iff", ORTHOGONAL, ["Eq", [MUL, 0, [NORM, 3, 2]], ["Fit.cross", 3, 2, 1]]])
        self.assertEqual(claim("optimalIff", 4), ["Iff", [OPT, 3, 2, 1, 0], ORTHOGONAL])
        self.assertEqual(claim("geometricGap", 5), PERP_GAP)
        self.assertEqual(term("geometricGap", 6), [
            "Iff.mpr", ["sub_eq_iff_eq_add'"], ["Geometry.lossSum", 5, 4, 3, 2, 1, 0]])
        start, move, split, finish = links(term("lossSum", 6))
        self.assertEqual(start, ["Geometry.lossLength", 5, 4, 3, 2])
        self.assertEqual(move[-1], ["Geometry.shift", 5, 4, 3, 2, 1])
        r, change = [RES, 5, 4, 3, 1], [SUB, 2, 1]
        self.assertEqual(split, [
            "Geometry.orthogonalDifference", 5, r, [SCALE, 5, change, 4],
            ["Geometry.scaledPerpendicular", 5, 4, r, 0, change]])
        self.assertEqual(finish[-2:], [["Eq.symm", ["Geometry.lossLength", 5, 4, 3, 1]],
                                      ["Geometry.lengthScale", 5, 4, change]])
        expansion = constants(rows["Geometry.orthogonalDifference"])
        self.assertTrue({"Coordinates.dotSymmetry", "Coordinates.dotSubLeft",
                         "Coordinates.dotSubRight"} <= expansion)

        # Follow local references, including helper definitions. The only
        # dependency on Fit along this route is the definition of loss.
        pending, seen = ["Geometry.geometricGap"], set()
        while pending:
            name = pending.pop()
            if name not in seen:
                seen.add(name)
                pending.extend(constants(rows[name]) & rows.keys())
        dependencies = set().union(*(constants(rows[k]) for k in seen))
        self.assertTrue({"Geometry.shift", "Geometry.orthogonalDifference",
                         "Geometry.lengthScale", "Geometry.scaledPerpendicular"} <= seen)
        self.assertEqual({d for d in dependencies if d.startswith("Fit.")}, {"Fit.loss"})
        self.assertNotIn(DIV, dependencies)
        print("  geometric gap uses", sorted(seen), "without division or a row expansion")

        self.assertEqual(claim("hasProjection", 3), ["Exists", ["lambda", "Real", ORTHOGONAL]])
        tag, choice, positive, zero = term("hasProjection", 3)
        self.assertEqual((tag, choice),
                         ("Or.casesOn", ["lt_or_eq_of_le", ["Sample.nonnegative", 2, 1]]))
        self.assertEqual(positive[:2], ["lambda", ["LT.lt", ZERO, [NORM, 2, 1]]])
        slope = [DIV, ["Fit.cross", 3, 2, 1], [NORM, 3, 2]]
        self.assertEqual(positive[2], [
            "Exists.intro", slope, ["Iff.mpr", ["Geometry.normalIff", 3, 2, 1, slope],
                                    ["Fit.solveNormal", 3, 2, 1, 0]]])
        self.assertEqual(zero, [
            "lambda", ["Eq", ZERO, [NORM, 2, 1]], ["Exists.intro", ZERO,
            ["Iff.mpr", ["Geometry.normalIff", 3, 2, 1, ZERO],
             ["Fit.normalAtZero", 3, 2, 1, ["Eq.symm", 0], ZERO]]]])
        self.assertEqual(claim("uniqueFit", 5), two_minima(
            ["Eq", [SCALE, 6, 3, 5], [SCALE, 6, 2, 5]]))
        self.assertEqual(claim("uniqueResidual", 5), two_minima(
            ["Eq", [RES, 6, 5, 4, 3], [RES, 6, 5, 4, 2]]))
        self.assertEqual(claim("uniqueCoefficientIff", 3), [
            "Iff", ["forall", "Real", ["forall", "Real", two_minima(["Eq", 3, 2])]],
            ["LT.lt", ZERO, [NORM, 2, 1]]])
        self.assertTrue({"Fit.everySlope", "zero_ne_one"}
                        <= constants(rows["Geometry.positiveOfUnique"]))
        self.assertTrue({"Fit.onlySlope", "Geometry.zeroFit"}
                        <= constants(rows["Geometry.uniqueFit"]))
        print("  the zero branch uses coefficient zero and no quotient, only positive energy"
              " determines the coefficient uniquely")

    def test_same_gap(self):
        source = (ROOT / "tests/formal/ProjectionComparison.lean").read_text(encoding="utf-8")
        names = ["ProjectionComparison." + s for s in ("byGeometry", "byRows", "uniqueIffNonzero")]
        original, found = (inspect(source, dict.fromkeys(names, "theorem"), (), environment=p.env)
                           for p in (self.reference, self.generated))
        for name in names:
            self.assertEqual(summarize(original[name]), summarize(found[name]), name)
        geometric, rows, criterion = (found[k] for k in names)
        self.assertEqual(statement(geometric, 5), GAP)
        self.assertEqual(statement(rows, 5), PERP_GAP)
        self.assertEqual(proof(geometric, 6), ["Geometry.geometricGap", 5, 4, 3, 2, 1,
                         ["Iff.mpr", ["Geometry.normalIff", 5, 4, 3, 1], 0]])
        self.assertEqual(proof(rows, 6), ["Fit.gap", 5, 4, 3, 2, 1,
                         ["Iff.mp", ["Geometry.normalIff", 5, 4, 3, 1], 0]])
        self.assertTrue({"Sample.positiveIff", "Geometry.uniqueCoefficientIff"}
                        <= constants(criterion))
        self.assertEqual(statement(criterion, 3)[-1],
                         ["Exists", ["lambda", ["Fin", 2], ["Ne", [2, 0], ZERO]]])
        ls = inspect(self.loss.emitted, LOSS_NAMES, (), environment=self.generated.env)["Fit.gap"]
        self.assertEqual(summarize(ls)["type"], summarize(geometric)["type"])
        self.assertNotEqual(summarize(ls)["body"], summarize(geometric)["body"])
        self.assertTrue({"Fit.normalFactor", "Fit.difference"} <= constants(ls))
        print("  LS01 and VE02 agree under both hypotheses, using distinct proofs of the same type")

    def test_coordinates(self):
        rows = checked(self, expected(EXAMPLE), self.reference, self.generated, self.example)
        for i, value in enumerate((TWO, THREE), start=1):
            helper = rows[f"Geometry.remainderTwo._proof_{i}"]
            self.assertEqual(statement(helper), ["Nat.AtLeastTwo", [ADD, value, TWO]])
            self.assertEqual(proof(helper), ["instNatAtLeastTwo"])
            self.assertFalse(helper["axioms"])

        x, y = "Observed.xTwo", "Observed.yTwo"
        remainder, zero = "Geometry.remainderTwo", "Observed.zeros"
        self.assertEqual(proof(rows[remainder]), [RES, TWO, x, y, [DIV, FOUR, FIVE]])
        for key, index, value in (("firstCoordinate", ZERO, SIX),
                                  ("secondCoordinate", ONE, [SUB, ZERO, THREE])):
            pos = ["Fin.mk", index, ["of_decide_eq_true", ["rfl"]]]
            self.assertEqual(statement(rows["Geometry." + key]),
                             ["Eq", [remainder, pos], [DIV, value, FIVE]])
        cancellation = rows["Geometry.cancelPair"]
        self.assertEqual(statement(cancellation), ["Eq", [DOT, TWO, x, remainder], ZERO])
        self.assertTrue({"Geometry.firstCoordinate", "Geometry.secondCoordinate",
                         "Fin.sum_univ_two", "cancelNumerators"} <= constants(cancellation))
        self.assertFalse({"Observed.normalTwo", "Geometry.normalIff"} & constants(cancellation))
        self.assertIn("Observed.normalTwo", constants(rows["Geometry.perpendicularPair"]))
        self.assertIn("Geometry.cancelPair", constants(rows["Geometry.optimalPair"]))
        self.assertEqual(statement(rows["Geometry.pairGap"], 1), [
            "Eq", [SUB, ["Fit.loss", TWO, x, y, 0], [DIV, numeral(9), FIVE]],
            [MUL, FIVE, [POW, [SUB, 0, [DIV, FOUR, FIVE]], TWO]]])
        self.assertEqual(statement(rows["Geometry.differentCoefficients"]), [
            "And", ["Ne", ZERO, ONE], ["And", [OPT, TWO, zero, y, ZERO],
            ["And", [OPT, TWO, zero, y, ONE],
             ["Eq", [SCALE, TWO, ZERO, zero], [SCALE, TWO, ONE, zero]]]]])
        self.assertEqual(statement(rows["Geometry.arbitraryCoefficient"], 1), [
            "And", ["Eq", [SCALE, TWO, 0, zero], ["Coordinates.zeros", TWO]],
            [PERP, TWO, zero, [RES, TWO, zero, y, 0]]])
        self.assertEqual(statement(rows["Geometry.emptyResidual"], 3),
                         [PERP, ZERO, 2, [RES, ZERO, 2, 1, 0]])
        print("  (6/5, -3/5) cancels against (1, 2) term by term, minimum 9/5")
        print("  0 and 1 give the same zero fit, every empty residual is orthogonal")

    def test_imported_reals(self):
        code = self.geometry.emitted
        self.assertEqual(code.count("noncomputable def «residual»"), 1)
        self.assertIn("\ndef «perpendicular»", code)
        self.assertNotIn("_root_.Finset.sum", code)
        old = code.replace("noncomputable def «residual»", "def «residual»")
        rejected = json.loads(command([PREVIEW, "library-import"], expected=2, payload=encode({
            "module": self.geometry.name, "code": old})))
        self.assertEqual(rejected["diagnostics"][0]["code"], "library.unsupported")
        self.assertIsNone(rejected["emission"])
        result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=old,
                                env=self.generated.env, text=True, capture_output=True, timeout=180)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("failed to compile definition", result.stdout)
        self.assertIn("depends on 'Coordinates.minus'", result.stdout)
        print("  unmarked real family rejected on readback and by Lean", result.stdout.strip())

    def test_changed_hypotheses(self):
        reject_changed(self, self.geometry.text, self.generated.env, [
            ("value minus(n, y, scale(n, a, x))", "value minus(n, x, scale(n, a, y))",
             "Coordinates.lengthSquared n (residual n x y a) = Fit.loss n x y a"),
            ("↔ a * energy(n, x) = cross(n, x, y)", "↔ a * energy(n, x) = cross(n, y, y)",
             "a * Sample.energy n x = Fit.cross n y y"),
            ("scale(n, t - a, x)", "scale(n, t + a, x)", "t + a"),
            ("assume h : perpendicular(n, u, v)", "assume h : perpendicular(n, u, u)",
             "perpendicular n u u"),
            ("show loss(n, x, y, t) - loss(n, x, y, a) = energy(n, x) * (t - a) ^ 2",
             "show loss(n, x, y, t) - loss(n, x, y, a) = energy(n, y) * (t - a) ^ 2",
             "Sample.energy n y * (t - a) ^ 2"),
            ("show scale(n, a, x) = scale(n, b, x)", "show a = b", "a = b : Prop"),
        ], library=PROJECTION)

    def test_changed_pair(self):
        reject_changed(self, self.example.text, self.generated.env, [
            ("show remainderTwo[0] = 6 / 5", "show remainderTwo[1] = 6 / 5", "6 / 5"),
            ("show remainderTwo[1] = (0 - 3) / 5", "show remainderTwo[1] = 3 / 5", "= 3 / 5"),
            ("value residual(2, xTwo, yTwo, 4 / 5)", "value residual(2, xTwo, yTwo, 5 / 4)",
             "remainderTwo ⟨0,"),
            ("show dot(2, xTwo, remainderTwo) = 0", "show dot(2, yTwo, remainderTwo) = 0",
             "Coordinates.dot 2 Observed.yTwo remainderTwo"),
            ("scale(2, a, zeroInput) = zeros(2)", "scale(2, a, xTwo) = zeros(2)",
             "Coordinates.scale 2 a Observed.xTwo = Coordinates.zeros 2"),
        ], library=PAIR)
