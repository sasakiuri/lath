"""VE01 • Real vectors indexed by a common finite domain."""

import json
import subprocess
import tempfile
import unittest

from tests.formal_audit import encode
from tests.formal_finite import numeral, reject_changed, total
from tests.formal_fit import Manuscript, Project, checked, constants
from tests.formal_functions import inspect, mathlib_environment, preview, recover
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT
from tests.formal_scalars import PREVIEW, command
from tests.qualification_editor import channel, location
from tests.qualification_h02 import packet
from tests.qualification_st01 import after


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin")
NAMES = ("plus minus scale zeros dot lengthSquared sameEmpty dotEmpty scaleZero dotSymmetry "
         "dotSelf dotAddLeft dotAddRight dotSubLeft dotSubRight dotScaleLeft dotScaleRight pair "
         "dotPair swappedPair").split()
DEFINITIONS = {"plus", "minus", "scale", "zeros", "dot", "lengthSquared", "pair"}
EXPECTED = {"Coordinates." + n: "definition" if n in DEFINITIONS else "theorem" for n in NAMES}
COMPARISON = ("addition subtraction scaling product fromLibrary toLibrary zeroDimension "
              "twoDimensions").split()
MIXED = ROOT / "tests/formal/MixedDimensions.lath"
ADD, SUB, MUL = "HAdd.hAdd", "HSub.hSub", "HMul.hMul"
DOT, PAIR = "Coordinates.dot", "Coordinates.pair"
ZERO, ONE, TWO = map(numeral, range(3))


def dot(x, y):
    return [DOT, 3, x, y]


class Vectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vectors = Manuscript.read("Coordinates.Vectors", IMPORTS)
        env = mathlib_environment()
        cls.reference, cls.generated = (Project(cls.enterClassContext(tempfile.TemporaryDirectory()),
                                                env) for _ in range(2))
        cls.reference.build(cls.vectors.name, cls.vectors.reference)
        cls.generated.build(cls.vectors.name, cls.vectors.emitted)

    def test_coordinate_laws(self):
        rows = checked(self, EXPECTED, self.reference, self.generated, self.vectors)

        def claim(name, count):
            return after(rows["Coordinates." + name]["typeExpr"], count, "forall")

        def body(name, count):
            return after(rows["Coordinates." + name]["bodyExpr"], count, "lambda")

        for row in rows.values():
            self.assertNotIn("Fin.instNatCast", constants(row))
        for name, op in (("plus", ADD), ("minus", SUB)):
            self.assertEqual(body(name, 4), [op, [2, 0], [1, 0]])
        self.assertEqual(body("scale", 4), [MUL, 2, [1, 0]])
        self.assertEqual(body("dot", 3), total(2, [MUL, [2, 0], [1, 0]]))
        self.assertEqual(body("lengthSquared", 2), [DOT, 1, 0, 0])
        self.assertEqual(claim("dotSelf", 2), [
            "Eq", ["Coordinates.lengthSquared", 1, 0], total(1, ["HPow.hPow", [1, 0], TWO])])
        self.assertEqual(claim("dotSymmetry", 3), ["Eq", [DOT, 2, 1, 0], [DOT, 2, 0, 1]])
        self.assertTrue({"Finset.sum_congr", "mul_comm"} <= constants(rows["Coordinates.dotSymmetry"]))
        for part, operation, op, rule, final in [
            ("Add", "Coordinates.plus", ADD, "add_mul", "Finset.sum_add_distrib"),
            ("Sub", "Coordinates.minus", SUB, "sub_mul", "Finset.sum_sub_distrib"),
            ("Scale", "Coordinates.scale", MUL, "mul_assoc", "Finset.mul_sum"),
        ]:
            left, right = "dot" + part + "Left", "dot" + part + "Right"
            lhs = dot([operation, 3, 2, 1], 0)
            if part == "Scale":
                rhs = dot(1, [operation, 3, 2, 0])
                l_value = r_value = [op, 2, dot(1, 0)]
            else:
                rhs = dot(2, [operation, 3, 1, 0])
                l_value = [op, dot(2, 0), dot(1, 0)]
                r_value = [op, dot(2, 1), dot(2, 0)]
            self.assertEqual(claim(left, 4), ["Eq", lhs, l_value])
            self.assertEqual(claim(right, 4), ["Eq", rhs, r_value])
            self.assertTrue({"Finset.sum_congr", rule, final} <= constants(rows["Coordinates." + left]))
            self.assertTrue({"Coordinates.dotSymmetry", "Coordinates." + left}
                            <= constants(rows["Coordinates." + right]))
            print("  both slots", operation, rule, final)
        self.assertEqual(claim("sameEmpty", 2), ["Eq", 1, 0])
        self.assertEqual(claim("dotEmpty", 2), ["Eq", [DOT, ZERO, 1, 0], ZERO])
        self.assertIn("Fin.elim0", constants(rows["Coordinates.sameEmpty"]))
        self.assertIn("Fin.sum_univ_zero", constants(rows["Coordinates.dotEmpty"]))
        self.assertEqual(claim("dotPair", 4), ["Eq", [DOT, TWO, [PAIR, 3, 2], [PAIR, 1, 0]],
                                               [ADD, [MUL, 3, 1], [MUL, 2, 0]]])
        self.assertEqual(claim("swappedPair", 0), [
            "Eq", [DOT, TWO, [PAIR, ONE, TWO], [PAIR, TWO, ONE]], numeral(4)])
        print("  empty dot product 0, (1,2) with (2,1) gives 4")

    def test_library_agreement(self):
        source = (ROOT / "tests/formal/DotComparison.lean").read_text(encoding="utf-8")
        names = {"DotComparison." + n: "theorem" for n in COMPARISON}
        before, after_rows = (inspect(source, names, (), environment=p.env)
                              for p in (self.reference, self.generated))
        for name in names:
            self.assertEqual(summarize(before[name]), summarize(after_rows[name]))
        for name in COMPARISON[:4]:
            row = after_rows["DotComparison." + name]
            self.assertEqual(after(row["bodyExpr"], 3, "lambda"), ["rfl"])
        original = set(("dotProduct_comm add_dotProduct dotProduct_add sub_dotProduct "
                        "dotProduct_sub smul_dotProduct dotProduct_smul").split())
        local = {"Coordinates." + name for name in NAMES if name.startswith(
            ("dotSymmetry", "dotAdd", "dotSub", "dotScale"))}
        using_lib = constants(after_rows["DotComparison.fromLibrary"])
        using_local = constants(after_rows["DotComparison.toLibrary"])
        self.assertTrue(original <= using_lib and local.isdisjoint(using_lib))
        self.assertTrue(local <= using_local and original.isdisjoint(using_local))
        self.assertEqual(len(local), 7)
        print("  both directions", sorted(original), sorted(local))

    def test_changed_coordinates(self):
        reject_changed(self, self.vectors.text, self.generated.env, (
            ("value ∑ i < n, x(i) * y(i)", "value ∑ i < n, x(i) * x(i)", "x i * x i = y i * y i"),
            ("dot(0, x, y) = 0", "dot(0, x, y) = 1", "dot 0 x y = 1"),
            ("dot(n, x, z) + dot(n, y, z)", "dot(n, x, z) + dot(n, x, z)", "dot n x z + dot n x z"),
            ("a * dot(n, x, y)", "a + dot(n, x, y)", "a + dot n x y"),
            ("= a * c + b * d", "= a * d + b * c", "a * d + b * c"),
            ("pair(2, 1)) = 4", "pair(2, 2)) = 4", "pair 2 2"),
        ), library=IMPORTS)

    def test_dimension_conflict(self):
        source = MIXED.read_text(encoding="utf-8")
        [error] = preview(source, accepted=False)["diagnostics"]
        start = source.encode().rindex(b"y)")
        self.assertEqual(error["span"], [start, start + 1])
        self.assertEqual(error["code"], "family.dimension")
        self.assertEqual((error["expectedDimension"], error["actualDimension"]), ("2", "3"))
        correct = source.replace("Fin(3)", "Fin(2)")
        out = preview(correct, library=IMPORTS)["emission"]
        code = recover(out, library=IMPORTS)["emission"]["code"]
        self.assertEqual(code, out["code"])
        # Introduce the incompatible domain on the Lean side as well.
        y = "«y» : ((_root_.Fin 2) → ℝ)"
        self.assertEqual(code.count(y), 1)
        wrong = code.replace(y, y.replace("Fin 2", "Fin 3"))
        bad = json.loads(command([PREVIEW, "library-import"], expected=2, payload=encode({
            "module": out["module"], "code": wrong})))
        self.assertEqual(bad["diagnostics"][0]["code"], "library.unsupported")
        self.assertIsNone(bad["emission"])
        for program, status in [(code, 0), (wrong, 1)]:
            proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=program,
                                  env=self.generated.env, text=True, capture_output=True, timeout=180)
            self.assertEqual(proc.returncode, status, proc.stdout + proc.stderr)
            if status:
                self.assertIn("application type mismatch", proc.stdout)
                self.assertIn("Fin 3 → ℝ : Type", proc.stdout)
                self.assertIn("expected to have type\n  Fin 2 → ℝ : Type", proc.stdout)
            else:
                self.assertFalse((proc.stdout + proc.stderr).strip())
        print("  both directions reject a third coordinate", error)

    def test_editor_dimensions(self):
        uri = "file:///MixedDimensions.lath"
        source = ("-- 🧮\n" + MIXED.read_text(encoding="utf-8")).replace("\n", "\r\n")
        start = source.encode().rindex(b"y)")
        digit = source.encode().index(b"Fin(3)") + 4
        with channel(self, "lsp") as (send, get):
            def diagnostics():
                for phase in ("unchecked", "checking", "rejected"):
                    self.assertEqual(get()["params"]["state"], phase)
                return get()["params"]

            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            before = diagnostics()
            issue, environment = before["diagnostics"]
            self.assertEqual(environment["code"], "module.environment")
            self.assertEqual(issue["code"], "family.dimension")
            self.assertEqual(issue["range"], location(source, start, start + 1))
            self.assertEqual(issue["message"], "Expected a family on Fin(2), found one on Fin(3).")
            self.assertEqual(issue["data"]["snapshot"], before["snapshot"])
            self.assertEqual(issue["data"]["version"], 1)
            send(packet("textDocument/didChange", textDocument=dict(uri=uri, version=2),
                        contentChanges=[dict(range=location(source, digit, digit + 1), text="2")]))
            updated = diagnostics()
            self.assertNotEqual(before["snapshot"], updated["snapshot"])
            self.assertEqual([d["code"] for d in updated["diagnostics"]], ["module.environment"])
            print("  corrected dimension clears only the argument diagnostic", issue["range"])
            send(packet("shutdown", 2))
            self.assertIsNone(get()["result"])
            send(packet("exit"))
