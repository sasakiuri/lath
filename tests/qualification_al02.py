"""Check two polymorphic calculations, their source views and their boundaries."""

import json
import subprocess
import unittest

from tests.formal_audit import encode, explicit_tree
from tests.formal_functions import inspect, mathlib_environment
from tests.formal_operations import applied, preview, product, recover, unit
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT
from tests.formal_scalars import PREVIEW, command
from tests.qualification_editor import channel
from tests.qualification_h02 import packet, span
from tools.formal_projects import require


EXAMPLE = ROOT / "docs/milestones/Calculations.lath"
SAMPLES = ROOT / "tests/formal"
EXCHANGE = "Examples.exchange"
UNIQUE = "Examples.inverseUnique"
EXPECTED = {EXCHANGE: "theorem", UNIQUE: "theorem"}


def inverse(carrier):
    monoid = ["CommMonoid.toMonoid", carrier, carrier - 1]
    group = ["Monoid.toSemigroup", carrier, monoid]
    return ["Eq", carrier, product(carrier, group, carrier - 2, 1), unit(carrier, monoid)]


def signature(row):
    """Check both equations on an arbitrary carrier, including instance projections."""
    require(row["levelParams"] == ["u"], "Specialized or changed universe")
    carrier = ("A", "implicit", {"succ": {"param": "u"}})
    if row["name"] == EXCHANGE:
        prefix = [carrier, ("p", "instImplicit", ["CommSemigroup", 0]),
                  ("a", "default", 1), ("b", "default", 2), ("c", "default", 3)]
        group = ["CommSemigroup.toSemigroup", 4, 3]
        left = product(4, group, 2, product(4, group, 1, 0))
        right = product(4, group, 1, product(4, group, 2, 0))
        target = ["Eq", 4, left, right]
    else:
        require(row["name"] == UNIQUE, "Unknown algebra statement")
        prefix = [carrier, ("p", "instImplicit", ["CommMonoid", 0]),
                  ("x", "implicit", 1), ("y", "implicit", 2), ("z", "implicit", 3),
                  ("hy", "default", inverse(4)), ("hz", "default", inverse(5))]
        target = ["Eq", 6, 3, 2]
    require(applied(row["typeExpr"], len(prefix), "forall") == (prefix, target),
            "Changed argument, hypothesis or conclusion")
    return len(prefix)


def steps(row):
    graph = row["bodyExpr"].copy()
    for _ in range(signature(row)):
        binder = graph["nodes"][graph["root"]]
        require(binder["kind"] == "lambda", "Missing proof argument")
        graph["root"] = binder["body"]
    term = explicit_tree(graph)
    final = []
    while term[0] == "Trans.trans":
        _, term, right = term
        final.append(right)
    return [term, *reversed(final)]


PROOFS = {
    EXCHANGE: [
        ["Eq.symm", ["Semigroup.mul_assoc", 2, 1, 0]],
        ["congrArg", ["lambda", 4, ["Mul.mul", 0, 1]], ["CommSemigroup.mul_comm", 2, 1]],
        ["Semigroup.mul_assoc", 1, 2, 0],
    ],
    UNIQUE: [
        ["Eq.symm", ["Monoid.one_mul", 3]],
        ["congrArg", ["lambda", 6, ["Mul.mul", 0, 4]], ["Eq.symm", 0]],
        ["congrArg", ["lambda", 6, ["Mul.mul", 0, 4]], ["CommMonoid.mul_comm", 4, 2]],
        ["Semigroup.mul_assoc", 2, 4, 3],
        ["congrArg", ["lambda", 6, ["Mul.mul", 3, 0]], 1],
        ["Monoid.mul_one", 2],
    ],
}


class Calculations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = mathlib_environment()
        cls.source = EXAMPLE.read_text(encoding="utf-8")

    def check_file(self, path):
        return inspect(path.read_text(encoding="utf-8"), EXPECTED, (), environment=self.env)

    def test_calculations(self):
        original = self.check_file(EXAMPLE.with_suffix(".lean"))
        cited = self.check_file(SAMPLES / "AlgebraCitations.lean")
        initial = preview(self.source)
        for name, law in [(EXCHANGE, "mul_left_comm"), (UNIQUE, "inv_unique")]:
            row = cited[name]
            n = signature(row)
            self.assertEqual(applied(row["bodyExpr"], n, "lambda")[1], [law, *reversed(range(n))])
            self.assertEqual(row["axioms"], [])
            self.assertEqual(summarize(row)["type"], summarize(original[name])["type"])
            self.assertNotEqual(summarize(row)["body"], summarize(original[name])["body"])
        for result in (initial, recover(initial["emission"])):
            out = result["emission"]
            self.assertEqual(out["names"], list(EXPECTED))
            rows = inspect(out["code"], EXPECTED, (), environment=self.env)
            for name, row in rows.items():
                self.assertEqual(steps(row), PROOFS[name])
                self.assertEqual(row["axioms"], [])
                self.assertEqual(summarize(row), summarize(original[name]))
                print("  checked", name, steps(row))

    def test_real_specialization(self):
        real = SAMPLES / "RealSpecialization.lean"
        for name, row in self.check_file(real).items():
            self.assertIn("ℝ", row["statement"])
            with self.assertRaisesRegex(ValueError, "Specialized"):
                signature(row)
            print("  rejected", name, row["statement"])
        payload = encode({"module": "Examples.Calculations", "code": real.read_text(encoding="utf-8")})
        refused = json.loads(command([PREVIEW, "library-import"], expected=2, payload=payload))
        self.assertEqual((refused["state"], refused["emission"]), ("rejected", None))

    def test_missing_law(self):
        for kind in ("semigroup", "monoid"):
            s = self.source.replace("commutative " + kind, kind)
            [issue] = preview(s, accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], "algebra.commutativity")
            self.assertEqual(s.encode()[slice(*issue["span"])], b"commutativity")
            print("  withheld exchange for", kind, issue)
        omitted = "".join(line for line in self.source.splitlines(True) if "commutativity(a, b)" not in line)
        for changed, fragment in [(omitted, "Semigroup.mul_assoc b a c"),
                                  (self.source.replace("reverse(hz)", "reverse(hy)"), "Eq.symm hy")]:
            p = preview(changed)
            self.assertFalse(p["mir"]["verified"])
            result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], env=self.env,
                                    input=p["emission"]["code"], text=True, capture_output=True, timeout=180)
            self.assertEqual((result.returncode, result.stderr), (1, ""))
            self.assertIn("type mismatch", result.stdout)
            self.assertIn(fragment, result.stdout)
            print(" ", result.stdout.strip())

    def test_display(self):
        uri = "file:///Calculations.lath"
        source = ("-- 𝔸\n" + self.source).replace("\n", "\r\n")
        previewed = preview(source)
        links = [node for node in previewed["mir"]["nodes"] if "equality" in node]
        self.assertEqual(len(links), 9)
        laws = ["associativity", "commutativity", "associativity",
                "leftIdentity", None, "commutativity", "associativity", None, "rightIdentity"]
        lines = [line.lstrip() for line in source.splitlines(True) if " by " in line]
        with channel(self, "lsp") as (send, get):
            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            for phase in ("unchecked", "checking", "rejected"):
                state = get()
                self.assertEqual((state["method"], state["params"]["state"]), ("$/lath/status", phase))
            event = get()
            self.assertEqual(event["method"], "textDocument/publishDiagnostics")
            self.assertEqual([d["code"] for d in event["params"]["diagnostics"]], ["module.environment"])
            last = None
            for i, (line, link, law) in enumerate(zip(lines, links, laws, strict=True)):
                equation, reason = line.strip().split(" by ")
                lhs, rhs = [s.strip() for s in equation.split("=")]
                self.assertEqual(bool(lhs), i in (0, 3))
                expected = [f"{lhs or last} = {rhs}", f"by {reason}"]
                last = rhs
                if law:
                    structure = "CommSemigroup" if i < 3 else "CommMonoid"
                    expected.append(f"p.{law} ({structure} A)")
                send(packet("textDocument/hover", i + 2, textDocument=dict(uri=uri),
                            position=span(source, reason)["start"]))
                answer = get()
                self.assertEqual(answer["id"], i + 2)
                view = answer["result"]
                self.assertEqual(view["contents"]["value"], "\n".join(expected))
                self.assertEqual(view["range"], span(source, line))
                data = view["data"]
                self.assertEqual(data["revision"], previewed["mir"]["revision"])
                self.assertEqual(data["snapshot"], event["params"]["snapshot"])
                self.assertEqual(data["link"], link["id"])
                self.assertEqual(data["number"], i + 1 if i < 3 else i - 2)
                self.assertEqual(data["laws"], link["equality"]["laws"])
                self.assertEqual(len(data["laws"]), int(bool(law)))
                self.assertFalse(data["verified"])
                print(" ", expected, view["range"])
            send(packet("shutdown", 11))
            self.assertIsNone(get()["result"])
            send(packet("exit"))
