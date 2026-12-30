"""LS02 • Strict minimum, constant loss and exact finite examples."""

from fractions import Fraction
import unittest

from tests.formal_finite import numeral, reject_changed
from tests.formal_fit import LOSS, SQUARES, Manuscript, checked, constants, normalized, projects
from tests.formal_functions import inspect, preview
from tests.formal_polynomials import audit_links
from tests.formal_proofs import summarize
from tests.formal_scalars import EXAMPLES
from tests.qualification_editor import channel, location
from tests.qualification_h02 import packet
from tests.qualification_st01 import after
from tests.qualification_w01 import replay


BEST = ("Fit.LossChange", "Mathlib.Data.Fin.Basic")
SAMPLES = ("Fit.BestSlope", "SampleArithmetic", "Mathlib.Data.Fin.Basic")
NUMBERS = ("sumTwoSquares sumTwoProducts twoAtZero fivePlusFour sumThreeSquares "
           "sumThreeProducts lossAtOne lossWithoutInputs fiveMinusFour").split()
THEORY = ("optimal normalMinimum solveNormal bestSlope uniqueBestSlope onlySlope crossZero "
          "normalAtZero flatLoss everySlope alternatives originGap fittedValue scaledValue").split()
DATA = ("identified xTwo yTwo energyTwo crossTwo pairLoss costAtOrigin positiveTwo slopeTwo "
        "optimumTwo normalTwo numerator minimumTwo xThree yThree energyThree crossThree positiveThree "
        "slopeThree optimumThree tripleLoss minimumThree distinctSlopes removingRow zeros energyZero "
        "zeroProduct zeroLoss bothSlopes zeroOptimal noUnconditionalUniqueness emptyCross emptyLoss "
        "emptyOptimal").split()
DEFINITIONS = {"xTwo", "yTwo", "xThree", "yThree", "zeros"}
ZERO, ONE, TWO = map(numeral, range(3))
DIV = "HDiv.hDiv"


def quotient(n, x, y):
    return [DIV, ["Fit.cross", n, x, y], ["Sample.energy", n, x]]


def real(value):
    p, q = value.as_integer_ratio()
    return numeral(p) if q == 1 else [DIV, numeral(p), numeral(q)]


def vector(values):
    tail = ["Matrix.vecEmpty"]
    for value in reversed(values):
        tail = ["Matrix.vecCons", numeral(value), tail]
    return tail


def statement(row, skip=0):
    return after(row["typeExpr"], skip, "forall")


def proof(row, skip=0):
    return after(row["bodyExpr"], skip, "lambda")


class BestSlope(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.best = Manuscript.read("Fit.BestSlope", BEST)
        cls.sample = Manuscript.read("Observed.FitExamples", SAMPLES)
        cls.reference, cls.generated = projects(cls, Manuscript.read("Sample.Squares", SQUARES),
                                                Manuscript.read("Fit.LossChange", LOSS), cls.best)
        cls.numeric = normalized("SampleArithmetic", NUMBERS)
        cls.lean = (EXAMPLES / "SampleArithmetic.lean").read_text(encoding="utf-8")
        cls.reference.build("SampleArithmetic", cls.lean)
        cls.generated.build("SampleArithmetic", cls.numeric["emission"]["code"])

    def test_checked_alternatives(self):
        expected = {"Fit." + n: "definition" if n == "optimal" else "theorem" for n in THEORY}
        rows = checked(self, expected, self.reference, self.generated, self.best)
        self.assertEqual(proof(rows["Fit.optimal"], 4), [
            "forall", "Real", ["LE.le", ["Fit.loss", 4, 3, 2, 1], ["Fit.loss", 4, 3, 2, 0]]])
        positive = ["LT.lt", ZERO, ["Sample.energy", 2, 1]]
        vanishes = ["Eq", ["Sample.energy", 2, 1], ZERO]
        t, a = ["Fit.loss", 5, 4, 3, 1], ["Fit.loss", 5, 4, 3, 0]
        strict = rows["Fit.uniqueBestSlope"]
        self.assertEqual(statement(strict, 3), [
            "forall", positive, ["forall", "Real", [
                "forall", ["Ne", 0, quotient(4, 3, 2)],
                ["LT.lt", ["Fit.loss", 5, 4, 3, quotient(5, 4, 3)], t]]]])
        self.assertIn("div_mul_cancel₀", constants(rows["Fit.solveNormal"]))
        self.assertTrue({"mul_pos", "sq_pos_of_ne_zero", "Fit.solveNormal", "Fit.gap"}
                        <= constants(strict))
        self.assertIn("Fit.uniqueBestSlope", constants(rows["Fit.onlySlope"]))
        self.assertEqual(statement(rows["Fit.flatLoss"], 3), [
            "forall", vanishes, ["forall", "Real", ["forall", "Real", ["Eq", t, a]]]])
        self.assertEqual(statement(rows["Fit.alternatives"], 3), [
            "Or", ["And", positive, [
                "And", ["Fit.optimal", 2, 1, 0, quotient(2, 1, 0)],
                ["forall", "Real", ["forall", ["Fit.optimal", 3, 2, 1, 0],
                                    ["Eq", 1, quotient(4, 3, 2)]]]]],
            ["And", vanishes, ["forall", "Real", ["Fit.optimal", 3, 2, 1, 0]]]])
        uses = {"crossZero": {"Sample.zeroEntry"}, "normalAtZero": {"Fit.crossZero"},
                "flatLoss": {"Fit.normalAtZero", "Fit.gap"}, "everySlope": {"Fit.flatLoss"}}
        for name, dependencies in uses.items():
            row = rows["Fit." + name]
            self.assertTrue(dependencies <= constants(row))
            for graph in ("typeExpr", "bodyExpr"):
                self.assertFalse(any(n.get("name") == DIV for n in row[graph]["nodes"]))
        print("  cancellation only in the positive branch, zero products in the flat branch")

    def test_arithmetic(self):
        expected = dict.fromkeys(NUMBERS, "theorem")
        output = self.numeric["emission"]
        before = inspect(self.lean, expected, (), environment=self.reference.env)
        after_rows = inspect(output["code"], expected, (), environment=self.generated.env)
        graph = self.numeric["resolution"]["mir"]
        names = {n["id"]: n["name"] for n in graph["nodes"] if n["kind"] == "binder"}
        self.assertEqual(list(names.values()), ["t"])
        for name, trace in zip(NUMBERS, self.numeric["derivations"], strict=True):
            # The reference uses norm_num. Compare the entire statement and assumptions.
            left, right = summarize(before[name]), summarize(after_rows[name])
            for key in ("name", "levelParams", "type", "statement", "axioms"):
                self.assertEqual(left[key], right[key], (name, key))
            audit_links(self, trace, "ℝ", names)
            self.assertIn(trace["links"][-1]["term"], output["code"])
            print("  audited", name, len(trace["links"]), "links,", trace["work"], "work units")
        path = EXAMPLES / "SampleArithmetic.lath"
        r = replay(path)
        self.assertEqual((r["status"], r["class"], r["verified"]), ("converted", "natural", True))
        self.assertEqual(r["fidelity"]["proofStructure"], "checked")
        self.assertFalse(r["dependsOnRetainedSource"])
        self.assertEqual(r["source"], path.read_text(encoding="utf-8"))
        self.assertEqual(r["reconstructed"].count("by algebraic normalization"), len(NUMBERS))
        self.assertNotIn("by Lean", r["reconstructed"])
        self.assertEqual([d["name"] for d in r["import"]["evidence"]["result"]["declarations"]],
                         NUMBERS)
        print("  all nine identities reconstructed and checked without retained input", flush=True)

    def test_four_samples(self):
        expected = {"Observed." + n: "definition" if n in DEFINITIONS else "theorem" for n in DATA}
        self.assertEqual(preview(self.sample.text, library=SAMPLES)["emission"]["names"],
                         list(expected))
        # The first vector literal introduces one implicit numeral certificate.
        helper = "Observed.xTwo._proof_1"
        expected[helper] = "theorem"
        rows = checked(self, expected, self.reference, self.generated, self.sample)
        self.assertEqual(statement(rows[helper]), ["Nat.AtLeastTwo", ["HAdd.hAdd", ZERO, TWO]])
        self.assertEqual(proof(rows[helper]), ["instNatAtLeastTwo"])
        self.assertFalse(rows[helper]["axioms"])

        def claim(name, skip=0):
            return statement(rows["Observed." + name], skip)

        slopes = []
        for suffix, sample in (("Two", [(1, 2), (2, 1)]), ("Three", [(1, 2), (2, 1), (1, 2)])):
            n = numeral(len(sample))
            x, y = "Observed.x" + suffix, "Observed.y" + suffix
            for column, values in zip((x, y), zip(*sample), strict=True):
                self.assertEqual(proof(rows[column]), vector(values))
            self.assertEqual(proof(rows["Observed.positive" + suffix]), [
                "Sample.positiveAt", n, x,
                ["Fin.mk", ZERO, ["of_decide_eq_true", ["Eq.refl", "Bool.true"]]],
                ["one_ne_zero"]])
            s = sum(i * i for i, _ in sample)
            t = sum(i * j for i, j in sample)
            a = Fraction(t, s)
            loss = sum((j - a * i) ** 2 for i, j in sample)
            slopes.append(quotient(n, x, y))
            self.assertEqual(claim("energy" + suffix), ["Eq", ["Sample.energy", n, x], numeral(s)])
            self.assertEqual(claim("cross" + suffix), ["Eq", ["Fit.cross", n, x, y], numeral(t)])
            self.assertEqual(claim("slope" + suffix), ["Eq", slopes[-1], real(a)])
            self.assertEqual(claim("optimum" + suffix), [
                "And", ["Fit.optimal", n, x, y, real(a)],
                ["forall", "Real", ["forall", ["Fit.optimal", n, x, y, 0], ["Eq", 1, real(a)]]]])
            self.assertEqual(claim("minimum" + suffix), [
                "Eq", ["Fit.loss", n, x, y, real(a)], real(loss)])
            print("  observations", sample, "S", s, "T", t, "slope", a, "loss", loss)
        self.assertEqual(claim("removingRow"), ["Ne", *slopes])
        zeros = [TWO, "Observed.zeros", "Observed.yTwo"]
        self.assertEqual(proof(rows["Observed.zeros"]), ["Function.const", ["Fin", TWO], ZERO])
        self.assertEqual(claim("energyZero"), ["Eq", ["Sample.energy", *zeros[:2]], ZERO])
        self.assertEqual(claim("zeroProduct"), ["Eq", ["Fit.cross", *zeros], ZERO])
        self.assertEqual(claim("zeroLoss"), [
            "forall", "Real", ["Eq", ["Fit.loss", *zeros, 0], numeral(5)]])
        self.assertEqual(claim("zeroOptimal"), ["forall", "Real", ["Fit.optimal", *zeros, 0]])
        self.assertEqual(proof(rows["Observed.noUnconditionalUniqueness"], 1), [
            "zero_ne_one", [0, *zeros, ZERO, ONE, ["Observed.zeroOptimal", ZERO],
                            ["Observed.zeroOptimal", ONE]]])
        self.assertEqual(claim("emptyCross", 2), ["Eq", ["Fit.cross", ZERO, 1, 0], ZERO])
        self.assertEqual(claim("emptyLoss", 3), ["Eq", ["Fit.loss", ZERO, 2, 1, 0], ZERO])
        self.assertEqual(claim("emptyOptimal", 3), ["Fit.optimal", ZERO, 2, 1, 0])
        self.assertIn("Sample.emptyEnergy", constants(rows["Observed.emptyOptimal"]))
        print("  zero inputs give loss 5 for all slopes, including 0 and 1. Empty loss is 0.")

    def test_changed_hypotheses(self):
        reject_changed(self, self.best.text, self.generated.env, (
            ("assume hs : 0 < energy(n, x)\n  let t", "assume hs : 0 ≤ energy(n, x)\n  let t",
             "0 ≤ Sample.energy"),
            ("assume ht : t ≠ cross(n, x, y) / energy(n, x)",
             "assume ht : t = cross(n, x, y) / energy(n, x)", "t = cross"),
            ("assume hs : energy(n, x) = 0\n  let t", "assume hs : energy(n, x) ≠ 0\n  let t",
             "Sample.energy n x ≠ 0"),
            ("0 < energy(n, x) ∧", "0 ≤ energy(n, x) ∧", "0 ≤ Sample.energy"),
            ("show cross(n, x, y) = 0", "show cross(n, x, y) = 1", "cross n x y = 1"),
        ), library=BEST)
        prefix, theorem, tail = self.best.text.partition("theorem uniqueBestSlope\n")
        changed = prefix + theorem + tail.replace("  assume hs : 0 < energy(n, x)\n", "", 1)
        [issue] = preview(changed, accepted=False)["diagnostics"]
        start = changed.encode().index(b"hs, positiveSquare")
        self.assertEqual(issue["code"], "scope.unknown")
        self.assertEqual(issue["span"], [start, start + 2])
        # The independently compiled gap is still usable when this later proof fails.
        use_gap = ("import Fit.LossChange\nexample (n : ℕ) (x y : Fin n → ℝ) (t a : ℝ)\n"
                   "    (h : a * Sample.energy n x = Fit.cross n x y) :\n"
                   "    Fit.loss n x y t - Fit.loss n x y a = Sample.energy n x * (t - a)^2 :=\n"
                   "  Fit.gap n x y t a h\n")
        self.generated.build("InspectGap", use_gap)
        print("  unresolved positive premise", issue["span"], "with the loss gap still available")

    def test_changed_samples(self):
        reject_changed(self, self.sample.text, self.generated.env, (
            ("= 9 / 5", "= 8 / 5", "Fit.loss 2 xTwo yTwo (4 / 5) * 5 = 8"),
            ("energy(2, xTwo) = 4 / 5", "energy(2, xTwo) = 5 / 4", "= 5 / 4"),
            ("cons(1, cons(2, cons(1, empty)))", "cons(1, cons(2, cons(0, empty)))", "xThree 2 ^ 2 = 6"),
            ("zeroOptimal(1)", "zeroOptimal(0)", "optimal 2 zeros yTwo 1"),
            ("loss(2, zeros, yTwo, t) = 5", "loss(2, zeros, yTwo, t) = 0",
             "(yTwo 1 - t * zeros 1) ^ 2 = 0"),
            ("loss(0, x, y, t) = 0", "loss(0, x, y, t) = 1", "loss 0 x y t = 1"),
        ), library=SAMPLES)

    def test_editor_premises(self):
        uri = "file:///BestSlope.lath"
        source = ("-- 𝕊\n" + self.best.text).replace("\n", "\r\n")
        raw = source.encode()
        mir = preview(source, library=BEST)["mir"]
        cases = [
            ("uniqueBestSlope", "hs", "hs, positiveSquare", "0 < energy(n, x)"),
            ("uniqueBestSlope", "ht", "ht)))", "t ≠ cross(n, x, y) / energy(n, x)"),
            ("flatLoss", "hs", "hs, a))", "energy(n, x) = 0"),
            ("onlySlope", "ht", "ht(cross", "optimal(n, x, y, t)"),
        ]
        ids = set()
        with channel(self, "lsp") as (send, get):
            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            for phase in ("unchecked", "checking", "rejected"):
                self.assertEqual(get()["params"]["state"], phase)
            published = get()["params"]
            self.assertEqual([d["code"] for d in published["diagnostics"]], ["module.environment"])
            for number, (title, name, use, assumption) in enumerate(cases, 2):
                start = raw.index(("theorem " + title + "\r\n").encode())
                origin = raw.index(("assume " + name + " : " + assumption).encode(), start) + 7
                premise = origin + len(name) + 3
                site = raw.index(use.encode(), premise)
                region = location(source, site, site + len(name))
                send(packet("textDocument/hover", number, textDocument=dict(uri=uri),
                            position=region["start"]))
                reply = get()
                self.assertEqual(reply["id"], number)
                view = reply["result"]
                self.assertEqual(view["range"], region)
                self.assertEqual(view["contents"]["value"], f"Assumption  {name} : {assumption}")
                data = view["data"]
                self.assertEqual(data["declarationRange"], location(source, origin, origin + len(name)))
                self.assertEqual(data["statementRange"],
                                 location(source, premise, premise + len(assumption.encode())))
                self.assertEqual(data["revision"], mir["revision"])
                self.assertEqual(data["snapshot"], published["snapshot"])
                self.assertEqual(data["version"], 1)
                self.assertFalse(data["verified"])
                ids.add(data["binder"])
                print("  hover", title, view["contents"]["value"], data["binder"])
            self.assertEqual(len(ids), len(cases))
            send(packet("shutdown", 6))
            self.assertIsNone(get()["result"])
            send(packet("exit"))
