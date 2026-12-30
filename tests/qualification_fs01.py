"""FS01 • Check position, proof, element type and multiplicity in both directions."""

from hashlib import sha256
import json
import subprocess
import unittest

from tests.formal_audit import encode, explicit_tree
from tests.formal_finite import LIBRARY, endpoints, family, numeral, reject_changed, total
from tests.formal_functions import mathlib_environment, preview, recover
from tests.formal_reference import ROOT
from tests.formal_scalars import PREVIEW, command
from tests.qualification_editor import channel
from tests.qualification_h02 import packet, span
from tests.qualification_st01 import after


EXAMPLE = ROOT / "docs/milestones/FiniteRows.lath"
EXPECTED = {
    "Examples.atPosition": "definition", "Examples.energy": "definition",
    "Examples.cross": "definition", "Examples.xs": "definition", "Examples.ys": "definition",
    "Examples.noRows": "theorem", "Examples.oneValue": "theorem",
    "Examples.firstAndLast": "theorem", "Examples.repeatedEnergy": "theorem",
    "Examples.repeatedCross": "theorem",
}


def vector(entries):
    term = ["Matrix.vecEmpty"]
    for entry in reversed(entries):
        term = ["Matrix.vecCons", numeral(entry), term]
    return term


def position(k):
    return ["Fin.mk", numeral(k), ["of_decide_eq_true", ["rfl"]]]


class FiniteRows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = EXAMPLE.read_text(encoding="utf-8")
        cls.env = mathlib_environment()

    def test_hidden_numeral(self):
        source = (ROOT / "tests/formal/WrappedColumn.lath").read_text(encoding="utf-8")
        source = source.replace("define wrongColumn", "use id as keep\n\ndefine wrongColumn")
        source = source.replace("A(i, 3)", "A(i, keep(3))")
        guard = "attribute [-instance] _root_.Fin.instOfNat\n"
        proof = "example : Rectangular.wrongColumn (fun _ j => 7 + j.val) 0 = 7 := rfl\n"
        for module in ("Mathlib.Data.Fin.Basic", "Init"):
            text = source.replace("Mathlib.Data.Fin.Basic", module)
            if module == "Init":
                # The ℕ notation comes from Mathlib. Keep the core control self-contained.
                text = text.replace("use id", "use Nat as Natural\nuse id").replace("ℕ", "Natural")
            out = preview(text, library=module)["emission"]
            self.assertEqual(recover(out, library=module)["emission"]["code"], out["code"])
            code = out["code"]
            self.assertEqual(code.count(guard), 1)
            self.assertEqual("Fin.instNatCast" in code, module != "Init")
            removed = code.replace(guard, "")
            rejected = json.loads(command([PREVIEW, "library-import"], expected=2, payload=encode({
                "module": out["module"], "code": removed})))
            self.assertEqual(rejected["diagnostics"][0]["code"], "library.unsupported")
            self.assertIsNone(rejected["emission"])
            for program, status in ((code, 1), (removed + proof, 0)):
                check = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=program,
                                       env=self.env, text=True, capture_output=True, timeout=180)
                self.assertEqual(check.returncode, status, check.stdout + check.stderr)
                if status:
                    self.assertIn("failed to synthesize", check.stdout)
                    self.assertIn("OfNat (Fin 3) 3", check.stdout)
                else:
                    self.assertFalse((check.stdout + check.stderr).strip())
            print("  blocked column id(3) in", module, "removing only the numeral guard reads 7")

    def test_nested_positions(self):
        source = (ROOT / "tests/formal/WrappedColumn.lath").read_text(encoding="utf-8")
        offset = source.encode().rindex(b"3)")
        [issue] = preview(source, accepted=False)["diagnostics"]
        self.assertEqual((issue["code"], issue["span"]), ("index.proof", [offset, offset + 1]))
        valid = source.replace("  type ℕ", "  let j : Fin(3)\n  type ℕ").replace("A(i, 3)", "A(i, j)")
        for change, expected, actual in (("A(i, i)", "3", "2"), ("A(j, j)", "2", "3")):
            bad = valid.replace("A(i, j)", change)
            [error] = preview(bad, accepted=False)["diagnostics"]
            self.assertEqual(error["code"], "index.dimension")
            self.assertEqual((error["expectedDimension"], error["actualDimension"]),
                             (expected, actual))
            print("  rejected", change, expected, actual, error["span"])
        lib = "Mathlib.Data.Fin.Basic"
        out = preview(valid, library=lib)["emission"]
        restored = recover(out, library=lib)["emission"]
        self.assertEqual(restored["code"], out["code"])
        # An OfNat literal wraps even without the Fin.instNatCast instance.
        # Reproduce the exact previous output by removing the column binder.
        old = out["code"].replace("attribute [-instance] _root_.Fin.instOfNat\n", "")
        old = old.replace(" («j» : (_root_.Fin 3))", "").replace("«A» «i» «j»", "«A» «i» 3")
        self.assertEqual(sha256(old.encode()).hexdigest(),
                         "e000483b95610f973897d2d6a24b2a650bc99f5d375a9d382e8465af06d4fae4")
        rejected = json.loads(command([PREVIEW, "library-import"], expected=2, payload=encode({
            "module": out["module"], "code": old})))
        self.assertEqual(rejected["diagnostics"][0]["code"], "library.unsupported")
        self.assertIsNone(rejected["emission"])
        examples = """example (A : Fin 2 → Fin 3 → ℕ) (i : Fin 2) :
    Rectangular.wrongColumn A i = A i 0 := rfl
example : Rectangular.wrongColumn (fun _ j => 7 + j.val) 0 = 7 := rfl
"""
        correct = """example (A : Fin 2 → Fin 3 → ℕ) (i : Fin 2) (j : Fin 3) :
    Rectangular.wrongColumn A i j = A i j := rfl
example : Rectangular.wrongColumn (fun _ j => 7 + j.val) 0 2 = 9 := rfl
"""
        for program in (old + examples, restored["code"] + correct):
            proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=program,
                                  env=self.env, text=True, capture_output=True, timeout=180)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertFalse((proc.stdout + proc.stderr).strip())
        print("  legacy column 3 reads column 0 (7), explicit column 2 reads 9")

    def test_no_implicit_wrap(self):
        source = """module Example.Indices
import Mathlib.Algebra.BigOperators.Fin
namespace Example

define total
  let y : Fin(1) → ℕ
  type ℕ
  value ∑ i < 2, y(i)
end
"""
        variable = source.replace("let y : Fin(1)", "let n : ℕ\n  let y : Fin(n + 1)").replace(
            "i < 2", "i < n")
        for text, expected, actual in ((source, "1", "2"), (variable, "n + 1", "n")):
            [issue] = preview(text, accepted=False)["diagnostics"]
            start = text.encode().index(b"y(i)") + 2
            self.assertEqual(issue["span"], [start, start + 1])
            self.assertEqual(issue["code"], "index.dimension")
            self.assertEqual((issue["expectedDimension"], issue["actualDimension"]),
                             (expected, actual))
            print("  rejected different direct bounds", expected, actual, issue["span"])
        natural = source.replace("  type", "  let k : ℕ\n  type").replace("∑ i < 2, y(i)", "y(k)")
        for text in (natural, natural.replace("y(k)", "y((k : Fin(1)))")):
            [issue] = preview(text, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], "index.proof")
        guard = "attribute [-instance] _root_.Fin.instNatCast\n"
        # An imported function can hide the index domain until elaboration.
        # Both emitted programs must still reject the change. Removing the
        # guard must reproduce the old result on the same Lean pin.
        for text, position, found, evaluation in [
            (source, "i", "Fin 2", "Example.total ![7] = 14"),
            (natural, "k", "ℕ", "Example.total ![7] 200 = 7"),
        ]:
            wrapped = text.replace("define total", "use id as keep\n\ndefine total")
            wrapped = wrapped.replace(f"y({position})", f"y(keep({position}))")
            out = preview(wrapped, library=LIBRARY)["emission"]
            back = recover(out, library=LIBRARY)["emission"]
            code = out["code"]
            self.assertEqual(code, back["code"])
            self.assertEqual(code.count(guard), 1)
            unguarded = code.replace(guard, "")
            for body, status in [(code, 1), (unguarded + f"example : {evaluation} := by decide\n", 0)]:
                proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=body,
                                      capture_output=True, text=True, env=self.env, timeout=180)
                self.assertEqual(proc.returncode, status, proc.stdout + proc.stderr)
                if status:
                    self.assertIn("error: application type mismatch", proc.stdout)
                    self.assertIn(f"has type\n  {found} : Type", proc.stdout)
                    self.assertIn("expected to have type\n  Fin 1 : Type", proc.stdout)
                else:
                    self.assertFalse((proc.stdout + proc.stderr).strip())
            payload = encode({"module": out["module"], "code": unguarded})
            reply = json.loads(command([PREVIEW, "library-import"], expected=2, payload=payload))
            self.assertEqual(reply["diagnostics"][0]["code"], "library.unsupported")
            self.assertIsNone(reply["emission"])
            print("  prevented implicit conversion from", found, "to Fin 1. Unguarded:", evaluation)

    def test_positions(self):
        reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")
        rows = endpoints(self, self.source, reference, EXPECTED, self.env)
        lookup = rows["Examples.atPosition"]
        self.assertEqual(lookup["levelParams"], ["u"])
        self.assertEqual(lookup["axioms"], [])
        # Under A, n, f and k the proof relates k to n. The two explicit
        # arguments of the constructor are that same k and its witness.
        self.assertEqual(after(lookup["typeExpr"], 1, "forall"),
                         ["forall", "Nat", ["forall", ["forall", ["Fin", 0], 2],
                          ["forall", "Nat", ["forall", ["LT.lt", 0, 2], 4]]]])
        self.assertEqual(after(lookup["bodyExpr"], 5, "lambda"), [2, ["Fin.mk", 1, 0]])

        def tree(name, key="bodyExpr"):
            return explicit_tree(rows["Examples." + name][key])

        self.assertEqual(tree("energy"), ["lambda", "Nat", ["lambda", family(0),
                         total(1, ["HMul.hMul", [1, 0], [1, 0]])]])
        self.assertEqual(tree("cross"), ["lambda", "Nat", ["lambda", family(0),
                         ["lambda", family(1), total(2, ["HMul.hMul", [2, 0], [1, 0]])]]])
        for size, name, lemma, value in [
            (0, "noRows", "Fin.sum_univ_zero", numeral(0)),
            (1, "oneValue", "Fin.sum_univ_one", [0, position(0)]),
        ]:
            n = numeral(size)
            self.assertEqual(tree(name, "typeExpr"),
                             ["forall", family(n), ["Eq", total(n, [1, 0]), value]])
            self.assertEqual(tree(name), ["lambda", family(n), [lemma, 0]])
        sample = [(1, 2), (2, 1), (1, 2)]
        for name, entries in zip(("xs", "ys"), zip(*sample), strict=True):
            self.assertEqual(tree(name, "typeExpr"), family(numeral(len(sample))))
            self.assertEqual(tree(name), vector(entries))
        self.assertEqual(tree("firstAndLast", "typeExpr"),
                         ["Eq", ["Examples.xs", position(0)], ["Examples.xs", position(2)]])
        for name, operation, inputs, count in [
            ("repeatedEnergy", "energy", ["xs"], sum(x*x for x, _ in sample)),
            ("repeatedCross", "cross", ["xs", "ys"], sum(x*y for x, y in sample)),
        ]:
            arguments = ["Examples." + item for item in inputs]
            self.assertEqual(tree(name, "typeExpr"), ["Eq", ["Examples." + operation,
                             numeral(len(sample)), *arguments], numeral(count)])
            self.assertEqual(tree(name), ["Fin.sum_univ_three", ["lambda", ["Fin", numeral(3)],
                             ["HMul.hMul", [arguments[0], 0], [arguments[-1], 0]]]])
            print(" ", sample, operation, count)

    def test_bounds_and_scopes(self):
        for old, new, reason in [
            ("f[k, hk]", "f[0]", "index.proof"),
            ("f[k, hk]", "f[k, h]", "scope.unknown"),
            ("xs[2]", "xs[3]", "index.outOfRange"),
            ("xs[2]", "xs(3)", "index.proof"),
            ("(∑ i < 0, x(i)) = 0", "x[0] = 0", "index.outOfRange"),
            ("∑ i < n, x(i) * x(i)", "∑ i < n + 1, x(i) * x(i)", "index.dimension"),
            ("∑ i < n", "∑ i < i", "scope.unknown"),
            ("∑ i < n", "∑ n < n", "scope.duplicate"),
            ("∑ i < n", "∑ i < n, ∑ i < n", "scope.duplicate"),
            ("= x[0]", "= x(i)", "scope.unknown"),
        ]:
            changed = self.source.replace(old, new, 1)
            self.assertNotEqual(changed, self.source)
            [issue] = preview(changed, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], reason)
            print("  rejected", new, reason, issue["span"])
        out = preview(self.source, library=LIBRARY)["emission"]
        for old, new in [("Fin.mk 2", "Fin.mk 3"), ("Finset.univ", "Finset.range"),
                         ("of_decide_eq_true rfl", "of_decide_eq_true _")]:
            code = out["code"].replace(old, new, 1)
            self.assertNotEqual(out["code"], code)
            payload = encode({"module": out["module"], "code": code})
            result = json.loads(command([PREVIEW, "library-import"], expected=2, payload=payload))
            self.assertEqual((result["state"], result["emission"]), ("rejected", None))
            self.assertEqual(result["diagnostics"][0]["code"], "library.unsupported")

    def test_changed_evidence(self):
        reject_changed(self, self.source, self.env, (
            ("hk : k < n", "hk : k ≤ n", "k < n : Prop"),
            ("value f[k, hk]", "value f[k + 1, hk]", "k + 1 < n : Prop"),
            ("type A\n  value f", "type ℕ\n  value f", "ℕ : Type"),
            ("= xs[2]", "= xs[1]", "xs ⟨0, ⋯⟩ = xs ⟨1, ⋯⟩"),
            ("energy(3, xs) = 6", "energy(3, xs) = 5", "energy 3 xs = 5"),
            ("cross(3, xs, ys) = 6", "cross(3, xs, ys) = 4", "cross 3 xs ys = 4"),
        ))

    def test_editor_bounds(self):
        uri = "file:///FiniteRows.lath"
        source = ("-- 𝕀\n" + self.source).replace("\n", "\r\n")
        with channel(self, "lsp") as (send, get):
            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            for phase in ("unchecked", "checking", "rejected"):
                status = get()
                self.assertEqual(status["params"]["state"], phase)
                self.assertFalse(status["params"]["verified"])
            published = get()["params"]
            self.assertEqual([d["code"] for d in published["diagnostics"]], ["module.environment"])
            for number, (item, text) in enumerate([
                ("Fin(0)", "Fin(0)\nNatural numbers below 0"),
                ("∑ i < n, x(i) * y(i)", "0 ≤ i < n\nFinset.sum over Fin(n)\nx(i) * y(i)"),
                ("f[k, hk]", "0 ≤ k < n\nA\nby hk"),
                ("xs[2]", "0 ≤ 2 < 3\nℕ\nby literal bound"),
            ], 2):
                region = span(source, item)
                send(packet("textDocument/hover", number, textDocument=dict(uri=uri),
                            position=region["start"]))
                reply = get()
                self.assertEqual(reply["id"], number)
                view = reply["result"]
                self.assertEqual(view["range"], region)
                self.assertEqual(view["contents"]["value"], text)
                self.assertEqual(view["data"]["finite"]["lower"], 0)
                self.assertEqual(view["data"]["revision"], sha256(source.encode()).hexdigest())
                self.assertEqual(view["data"]["snapshot"], published["snapshot"])
                self.assertFalse(view["data"]["verified"])
                print("  hover", item, region, repr(text))
            send(packet("shutdown", 6))
            self.assertIsNone(get()["result"])
            send(packet("exit"))
