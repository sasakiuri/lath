"""MX01 • Coordinate order in a rectangular matrix and its transpose."""

from hashlib import sha256
import json
import subprocess
import tempfile
import unittest

from tests.formal_audit import encode
from tests.formal_finite import numeral, reject_changed, total
from tests.formal_fit import Manuscript, Project, checked, constants, links, normalized
from tests.formal_functions import inspect, mathlib_environment, preview, recover
from tests.formal_polynomials import audit_links
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT
from tests.formal_scalars import EXAMPLES, PREVIEW, command
from tests.qualification_editor import channel, location
from tests.qualification_h02 import packet
from tests.qualification_st01 import after
from tests.qualification_ve01 import IMPORTS as VECTORS
from tests.qualification_w01 import replay


SUM = "Mathlib.Algebra.BigOperators.Fin"
ACTION = ("Coordinates.Vectors", SUM)
EXAMPLE = ("Rectangular.MatrixAction", "MatrixArithmetic", SUM)
NUMBERS = ("firstRowValue secondRowValue firstColumnValue secondColumnValue thirdColumnValue "
           "rowProduct columnProduct").split()
THEORY = ("act transpose rowDot column twice expandRows rearrange collectColumns transposeDot "
          "noRows noColumns").split()
DATA = ("upperRow lowerRow table vector weights byRows swapped byColumns upperValue lowerValue "
        "leftValue middleValue rightValue rowTotal columnTotal checkTranspose "
        "upperRow._proof_1 lowerRow._proof_2").split()
WRONG = ROOT / "tests/formal/WrongWidth.lath"
DOT, ACT, FLIP = "Coordinates.dot", "Rectangular.act", "Rectangular.transpose"
MUL = "HMul.hMul"
ZERO, ONE, TWO, THREE = map(numeral, range(4))


def names(items, count):
    return {"Rectangular." + name: "definition" if i < count else "theorem"
            for i, name in enumerate(items)}


def claim(row, count=0):
    return after(row["typeExpr"], count, "forall")


def proof(row, count=0):
    return after(row["bodyExpr"], count, "lambda")


def vector(*values):
    result = ["Matrix.vecEmpty"]
    for value in reversed(values):
        result = ["Matrix.vecCons", numeral(value) if isinstance(value, int) else value, result]
    return result


class Rectangular(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        vectors = Manuscript.read("Coordinates.Vectors", VECTORS)
        cls.action = Manuscript.read("Rectangular.MatrixAction", ACTION)
        cls.example = Manuscript.read("Rectangular.MatrixExample", EXAMPLE)
        cls.arithmetic = normalized("MatrixArithmetic", NUMBERS)
        cls.lean = (EXAMPLES / "MatrixArithmetic.lean").read_text(encoding="utf-8")
        env = mathlib_environment()
        cls.reference, cls.generated = (
            Project(cls.enterClassContext(tempfile.TemporaryDirectory()), env) for _ in range(2))
        for module in (vectors, cls.action):
            cls.reference.build(module.name, module.reference)
            cls.generated.build(module.name, module.recovered)
        cls.reference.build("MatrixArithmetic", cls.lean)
        cls.generated.build("MatrixArithmetic", cls.arithmetic["emission"]["code"])

    def test_arithmetic(self):
        expected = dict.fromkeys(NUMBERS, "theorem")
        original = inspect(self.lean, expected, (), environment=self.reference.env)
        program = self.arithmetic["emission"]["code"]
        computed = inspect(program, expected, (), environment=self.generated.env)
        for name, trace in zip(NUMBERS, self.arithmetic["derivations"], strict=True):
            before, result = summarize(original[name]), summarize(computed[name])
            for key in ("name", "levelParams", "type", "statement", "axioms"):
                self.assertEqual(before[key], result[key], (name, key))
            audit_links(self, trace, "ℝ", {})
            self.assertIn(trace["links"][-1]["term"], program)
            print("  arithmetic", name, len(trace["links"]), "links", trace["work"], "work")
        path = EXAMPLES / "MatrixArithmetic.lath"
        reading = replay(path)
        self.assertEqual((reading["status"], reading["class"], reading["verified"]),
                         ("converted", "natural", True))
        self.assertEqual(reading["source"], path.read_text(encoding="utf-8"))
        self.assertFalse(reading["dependsOnRetainedSource"])
        self.assertEqual(reading["fidelity"]["proofStructure"], "checked")
        self.assertNotIn("by Lean", reading["reconstructed"])
        self.assertEqual(reading["reconstructed"].count("by algebraic normalization"), len(NUMBERS))
        declarations = reading["import"]["evidence"]["result"]["declarations"]
        self.assertEqual([d["name"] for d in declarations], NUMBERS)

    def test_exchanged_sums(self):
        rows = checked(self, names(THEORY, 2), self.reference, self.generated, self.action)
        self.assertEqual(claim(rows[ACT], 4), ["forall", ["Fin", 3], "Real"])
        self.assertEqual(proof(rows[ACT], 4), [
            "lambda", ["Fin", 3], total(3, [MUL, [3, 1, 0], [2, 0]])])
        self.assertEqual(claim(rows[FLIP], 3),
                         ["forall", ["Fin", 1], ["forall", ["Fin", 3], "Real"]])
        self.assertEqual(proof(rows[FLIP], 3),
                         ["lambda", ["Fin", 1], ["lambda", ["Fin", 3], [2, 0, 1]]])
        self.assertEqual(claim(rows["Rectangular.twice"], 3),
                         ["Eq", [FLIP, 1, 2, [FLIP, 2, 1, 0]], 0])
        left = [DOT, 4, [ACT, 4, 3, 2, 1], 0]
        right = [DOT, 3, 1, [ACT, 3, 4, [FLIP, 4, 3, 2], 0]]
        # The innermost binder has index 0. Exchanging the sums must
        # exchange all three uses of the two binders in the product.
        by_rows = total(4, total(4, [MUL, [MUL, [4, 1, 0], [3, 0]], [2, 1]]))
        by_columns = total(3, total(5, [MUL, [MUL, [4, 0, 1], [3, 1]], [2, 0]]))
        expand, collect = "Rectangular.expandRows", "Rectangular.collectColumns"
        self.assertEqual(claim(rows[expand], 5), ["Eq", left, by_rows])
        self.assertEqual(claim(rows[collect], 5), ["Eq", by_columns, right])
        self.assertIn("Finset.sum_mul", constants(rows[expand]))
        self.assertTrue({"Finset.mul_sum", "Rectangular.rearrange"} <= constants(rows[collect]))
        identity = rows["Rectangular.transposeDot"]
        self.assertEqual(claim(identity, 5), ["Eq", left, right])
        self.assertEqual(links(proof(identity, 5)), [
            [expand, 4, 3, 2, 1, 0], ["Finset.sum_comm"], [collect, 4, 3, 2, 1, 0]])
        self.assertEqual(claim(rows["Rectangular.noRows"], 3),
                         ["Eq", [ACT, ZERO, 2, 1, 0], ["Coordinates.zeros", ZERO]])
        self.assertEqual(claim(rows["Rectangular.noColumns"], 3),
                         ["Eq", [ACT, 2, ZERO, 1, 0], ["Coordinates.zeros", 2]])
        print("  sum i < m then j < n, exchanged to j < n then i < m")
        print("  transpose twice is the original matrix, empty rows and columns both checked")

    def test_rectangular_example(self):
        rows = checked(self, names(DATA, 8), self.reference, self.generated, self.example)
        for i, name in enumerate(DATA[-2:]):
            row = rows["Rectangular." + name]
            self.assertEqual(claim(row), ["Nat.AtLeastTwo", ["HAdd.hAdd", numeral(i), TWO]])
            self.assertEqual(proof(row), ["instNatAtLeastTwo"])
            self.assertFalse(row["axioms"])

        first, second, table, u, v, forward, swapped, backward = [
            "Rectangular." + name for name in DATA[:8]]
        a, x, y = ((1, 2, 0), (0, 1, 3)), (1, 0, 2), (2, 1)
        for name, values in [(first, a[0]), (second, a[1]), (u, x), (v, y)]:
            self.assertEqual(proof(rows[name]), vector(*values))
        self.assertEqual(proof(rows[table]), vector(first, second))
        self.assertEqual(proof(rows[forward]), [ACT, TWO, THREE, table, u])
        self.assertEqual(proof(rows[swapped]), [FLIP, TWO, THREE, table])
        self.assertEqual(proof(rows[backward]), [ACT, THREE, TWO, swapped, v])

        def dot(left, right):
            return sum(i * j for i, j in zip(left, right, strict=True))

        images = [
            (forward, [dot(r, x) for r in a], ("upperValue", "lowerValue")),
            (backward, [dot(c, y) for c in zip(*a, strict=True)],
             ("leftValue", "middleValue", "rightValue")),
        ]
        for family, values, facts in images:
            for k, (value, fact) in enumerate(zip(values, facts, strict=True)):
                index = ["Fin.mk", numeral(k), ["of_decide_eq_true", ["rfl"]]]
                self.assertEqual(claim(rows["Rectangular." + fact]),
                                 ["Eq", [family, index], numeral(value)])
            print("  checked", family, values)
        left, right = dot(images[0][1], y), dot(x, images[1][1])
        self.assertEqual((left, right), (8, 8))
        by_rows, by_columns = [DOT, TWO, forward, v], [DOT, THREE, u, backward]
        for name, product, method in (("rowTotal", by_rows, "rowProduct"),
                                      ("columnTotal", by_columns, "columnProduct")):
            row = rows["Rectangular." + name]
            self.assertEqual(claim(row), ["Eq", product, numeral(left)])
            self.assertIn(method, constants(row))
            self.assertNotIn("Rectangular.transposeDot", constants(row))
        result = rows["Rectangular.checkTranspose"]
        self.assertEqual(claim(result), ["Eq", by_rows, by_columns])
        self.assertEqual(proof(result), ["Rectangular.transposeDot", TWO, THREE, table, u, v])
        print("  the two independent products agree at", left)

    def test_library_identity(self):
        source = (ROOT / "tests/formal/MatrixComparison.lean").read_text(encoding="utf-8")
        targets = {"MatrixComparison." + n: "theorem"
                   for n in ("action", "flip", "byLibrary", "byCoordinates")}
        original, found = (inspect(source, targets, (), environment=p.env)
                           for p in (self.reference, self.generated))
        for name in targets:
            self.assertEqual(summarize(original[name]), summarize(found[name]), name)
        for name, k in (("action", 4), ("flip", 3)):
            self.assertEqual(proof(found["MatrixComparison." + name], k), ["rfl"])
        for name, use, exclude in (
            ("byLibrary", "Matrix.dotProduct_mulVec", "Rectangular.transposeDot"),
            ("byCoordinates", "Rectangular.transposeDot", "Matrix.dotProduct_mulVec"),
        ):
            terms = constants(found["MatrixComparison." + name])
            self.assertTrue({"Matrix.mulVec_transpose", "dotProduct_comm", use} <= terms)
            self.assertNotIn(exclude, terms)
            print("  compared", name, "via", use)

    def test_incompatible_width(self):
        source = WRONG.read_text(encoding="utf-8")
        good = source.replace("let u : Fin(2)", "let u : Fin(3)")
        out = preview(good, library=VECTORS)["emission"]
        code = recover(out, library=VECTORS)["emission"]["code"]
        self.assertEqual(code, out["code"])
        for bad, name, axis, want, got in (
            (source, "u", None, "3", "2"),
            (good.replace("Fin(2) → Fin(3)", "Fin(2) → Fin(4)"), "A", 2, "3", "4"),
            (good.replace("Fin(2) → Fin(3)", "Fin(5) → Fin(3)"), "A", 1, "2", "5"),
        ):
            [error] = preview(bad, accepted=False)["diagnostics"]
            at = bad.encode().rindex(name.encode())
            self.assertEqual(error["span"], [at, at + 1])
            self.assertEqual(error["code"], "family.dimension")
            self.assertEqual(error.get("dimensionAxis"), axis)
            self.assertEqual((error["expectedDimension"], error["actualDimension"]), (want, got))
            print("  incompatible", name, "axis", axis, "expected", want, "found", got)
        for change, expected, actual in [
            ("∑ j < m, A(i, j)", "n", "m"), ("∑ j < n, A(j, i)", "m", "n")
        ]:
            changed = self.action.text.replace("∑ j < n, A(i, j)", change, 1)
            [issue] = preview(changed, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], "index.dimension")
            self.assertEqual((issue["expectedDimension"], issue["actualDimension"]),
                             (expected, actual))

        def check(program, status):
            proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=program,
                                  env=self.generated.env, text=True, capture_output=True,
                                  timeout=180)
            self.assertEqual(proc.returncode, status, proc.stderr + proc.stdout)
            if not status:
                self.assertFalse((proc.stderr + proc.stdout).strip())
            return proc.stdout

        check(code, 0)
        for fragment, replacement, wanted, found in [
            ("«u» : ((_root_.Fin 3)", "«u» : ((_root_.Fin 2)", "Fin 3", "Fin 2"),
            ("«A» : ((_root_.Fin 2) → ((_root_.Fin 3)", "«A» : ((_root_.Fin 2) → ((_root_.Fin 4)",
             "Fin 2 → Fin 3", "Fin 2 → Fin 4"),
        ]:
            self.assertEqual(code.count(fragment), 1)
            changed = code.replace(fragment, replacement)
            rejected = json.loads(command([PREVIEW, "library-import"], expected=2, payload=encode({
                "module": out["module"], "code": changed})))
            self.assertEqual(rejected["diagnostics"][0]["code"], "library.unsupported")
            self.assertIsNone(rejected["emission"])
            error = check(changed, 1)
            self.assertIn(f"has type\n  {found} → ℝ : Type", error)
            self.assertIn(f"expected to have type\n  {wanted} → ℝ : Type", error)
            print("  reverse reader and Lean both reject", found, "in place of", wanted)

    def test_editor_orders(self):
        uri = "file:///MatrixAction.lath"
        source = ("-- 🧮\n" + self.action.text).replace("\n", "\r\n")
        raw = source.encode()
        result = raw.index(b"theorem transposeDot")
        with channel(self, "lsp") as (send, get):
            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            for phase in ("unchecked", "checking", "rejected"):
                self.assertEqual(get()["params"]["state"], phase)
            published = get()["params"]
            self.assertEqual([d["code"] for d in published["diagnostics"]], ["module.environment"])
            term = "A(i, j) * u(j) * v(i)"
            identities = set()
            for k, (outer, m, inner, n) in enumerate((("i", "m", "j", "n"), ("j", "n", "i", "m"))):
                inside = f"∑ {inner} < {n}, {term}"
                full = f"∑ {outer} < {m}, {inside}"
                start = raw.index(full.encode(), result)
                for number, (name, bound, item, body) in enumerate([
                    (outer, m, full, inside), (inner, n, inside, term)
                ], 2 + 2 * k):
                    pos = raw.index(item.encode(), start)
                    region = location(source, pos, pos + len(item.encode()))
                    send(packet("textDocument/hover", number, textDocument=dict(uri=uri),
                                position=region["start"]))
                    reply = get()
                    self.assertEqual(reply["id"], number)
                    view = reply["result"]
                    self.assertEqual(view["range"], region)
                    self.assertEqual(view["contents"]["value"],
                                     f"0 ≤ {name} < {bound}\nFinset.sum over Fin({bound})\n{body}")
                    self.assertEqual(view["data"]["revision"], sha256(raw).hexdigest())
                    self.assertEqual(view["data"]["snapshot"], published["snapshot"])
                    self.assertFalse(view["data"]["verified"])
                    identities.add(view["data"]["finite"]["index"])
                    print("  position", name, "on", bound, region)
            self.assertEqual(len(identities), 4)
            send(packet("shutdown", 6))
            self.assertIsNone(get()["result"])
            send(packet("exit"))

    def test_changed_orders(self):
        reject_changed(self, self.action.text, self.generated.env, [
            ("value i ↦ ∑ j < n, A(i, j) * u(j)", "value i ↦ ∑ j < n, A(i, j) + u(j)",
             "act m n A u i"),
            ("value j ↦ i ↦ A(i, j)", "value j ↦ i ↦ A(j, i)", "Fin n"),
            ("A(i, j) * u(j) * v(i)) by exchangeSums",
             "A(i, j) * u(j) + v(i)) by exchangeSums", "Finset.sum_comm"),
            ("show act(m, 0, A, u) = zeros(m)", "show act(m, 0, A, u) ≠ zeros(m)", "zeros m"),
        ], library=ACTION)
        reject_changed(self, self.example.text, self.generated.env, [
            ("show byRows[0] = 1", "show byRows[1] = 1", "byRows"),
            ("value transpose(2, 3, table)",
             "value transpose(2, 3, cons(lowerRow, cons(upperRow, empty)))", "byColumns"),
            ("show byColumns[2] = 3", "show byColumns[2] = 4", "= 4"),
            ("0 * byColumns[1]", "1 * byColumns[1]", "byColumns"),
            ("show dot(2, byRows, weights) = 8", "show dot(2, byRows, weights) = 7", "8 = 7"),
        ], library=EXAMPLE)
