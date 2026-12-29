"""ST02 • Membership equivalence, the one valid image inclusion and a counterexample."""

from hashlib import sha256
import json
import subprocess
import unittest

from tests.formal_audit import encode, explicit_tree
from tests.formal_functions import inspect
from tests.formal_proofs import summarize
from tests.formal_reference import ROOT
from tests.formal_scalars import PREVIEW, command
from tests.formal_sets import environment, preview, recover
from tests.qualification_editor import channel, location
from tests.qualification_h02 import packet, span
from tests.qualification_st01 import after


EXAMPLE = ROOT / "docs/milestones/Intersections.lath"
ATTEMPT = ROOT / "tests/formal/WrongIntersection.lath"
PULL = "Examples.pullIntersection"
EXPECTED = {
    PULL: "theorem", "Examples.imageInclusion": "theorem",
    "Examples.collapse": "definition", "Examples.commonOutput": "theorem",
    "Examples.noJointWitness": "theorem", "Examples.unequalImages": "theorem",
}
COMPILED = ("Examples.collapse._cstage1", "Examples.collapse._cstage2")


def number(n):
    return ["OfNat.ofNat", ["nat", str(n)]]


def witness(n):
    return ["Exists.intro", number(n), ["And.intro", ["Eq.refl", number(n)],
                                         ["Eq.refl", number(0)]]]


class Intersections(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = environment()
        cls.source = EXAMPLE.read_text(encoding="utf-8")
        cls.reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")

    def test_both_directions(self):
        direct = inspect(self.reference, EXPECTED, COMPILED, environment=self.env)
        row = direct[PULL]
        self.assertEqual(row["levelParams"], ["u", "v"])
        self.assertEqual(after(row["typeExpr"], 5, "forall"), [
            "Eq", ["Set.preimage", 2, ["Inter.inter", 1, 0]],
            ["Inter.inter", ["Set.preimage", 2, 1], ["Set.preimage", 2, 0]]])
        # At the arbitrary input, the two different membership hypotheses
        # both project into their own pair of components.
        left = ["Membership.mem", ["Set.preimage", 3, ["Inter.inter", 2, 1]], 0]
        right = ["Membership.mem", ["Inter.inter", ["Set.preimage", 3, 2], ["Set.preimage", 3, 1]], 0]
        pair = ["And.intro", ["And.left", 0], ["And.right", 0]]
        self.assertEqual(after(row["bodyExpr"], 5, "lambda"), [
            "Set.ext", ["lambda", 4, ["Iff.intro", ["lambda", left, pair], ["lambda", right, pair]]]])
        inclusion = direct["Examples.imageInclusion"]
        self.assertEqual(after(inclusion["typeExpr"], 5, "forall"), [
            "forall", 3, ["forall", ["Membership.mem", ["Set.image", 3, ["Inter.inter", 2, 1]], 0],
                          ["Membership.mem", ["Inter.inter", ["Set.image", 4, 3], ["Set.image", 4, 2]], 1]]])
        self.assertEqual(explicit_tree(direct["Examples.collapse"]["bodyExpr"]),
                         ["Function.const", "Nat", number(0)])
        common = direct["Examples.commonOutput"]
        self.assertEqual(explicit_tree(common["bodyExpr"]), ["And.intro", witness(1), witness(2)])
        self.assertIn("Nat.zero_ne_one", direct["Examples.noJointWitness"]["proofDependencies"])
        final = direct["Examples.unequalImages"]["proofDependencies"]
        self.assertTrue({"Eq.mp", "Examples.commonOutput", "Examples.noJointWitness"} <= set(final))
        initial = preview(self.source)
        self.assertEqual(initial["emission"]["names"], list(EXPECTED))
        for endpoint in (initial, recover(initial["emission"])):
            rows = inspect(endpoint["emission"]["code"], EXPECTED, COMPILED, environment=self.env)
            for name in EXPECTED:
                self.assertEqual(rows[name]["axioms"], ["Quot.sound", "propext"] if name == PULL else [])
                self.assertEqual(summarize(rows[name]), summarize(direct[name]))
        print("  Set.ext and both implications matched, two distinct witnesses", witness(1), witness(2))

    def test_distinct_witnesses(self):
        source = ATTEMPT.read_text(encoding="utf-8")
        initial = preview(source)
        for endpoint in (initial, recover(initial["emission"])):
            mir = endpoint["mir"]
            nodes = {n["id"]: n for n in mir["nodes"]}
            [branch] = [n["id"] for n in nodes.values() if n.get("direction") == "backward"]
            steps = {e["to"] for e in mir["edges"] if e["from"] == branch and e["role"] == "step"}
            names = [nodes[e["to"]] for e in mir["edges"] if e["from"] in steps and e["role"] == "binds"]
            self.assertEqual([n["name"] for n in names], ["x", "inU", "leftValue", "z", "inV", "rightValue"])
            selected = {n["name"]: n["id"] for n in names if n.get("name") in ("x", "z", "inU", "inV")}
            self.assertEqual(set(selected), {"x", "inU", "z", "inV"})
            self.assertNotEqual(selected["x"], selected["z"])
            sites = {e["to"]: e["from"] for e in mir["edges"] if e["role"] == "binds"}
            self.assertEqual(sites[selected["x"]], sites[selected["inU"]])
            self.assertEqual(sites[selected["z"]], sites[selected["inV"]])
            self.assertNotEqual(sites[selected["x"]], sites[selected["z"]])
            check = self.reject_lean(endpoint["emission"]["code"])
            self.assertIn("error: application type mismatch", check)
            self.assertIn("z ∈ V : Prop\nbut is expected to have type\n  x ∈ V : Prop", check)
            print("  different witnesses", *check.splitlines()[-3:])

    def reject_lean(self, code):
        proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], env=self.env, input=code,
                              text=True, capture_output=True, timeout=180)
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stderr, "")
        return proc.stdout

    def test_editor_directions(self):
        initial = preview(self.source)
        for result in (initial, recover(initial["emission"])):
            mir = result["mir"]
            [step] = [n for n in mir["nodes"] if n.get("principle") == "Set.ext"]
            branches = [n for n in mir["nodes"] if n.get("inclusion")]
            self.assertEqual([b["direction"] for b in branches], ["forward", "backward"])
            self.assertEqual([b["element"] for b in branches], [step["element"]] * 2)
            forward, backward = branches
            self.assertNotEqual(forward["premise"], backward["premise"])
            self.assertEqual(forward["inclusion"]["from"], backward["inclusion"]["to"])
            self.assertEqual(forward["inclusion"]["to"], backward["inclusion"]["from"])

        uri = "file:///Intersections.lath"
        source = ("-- ∩ 𝔸\n" + self.source).replace("\n", "\r\n")
        branches = [n for n in preview(source)["mir"]["nodes"] if n.get("inclusion")]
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
            left, right = "preimage(f, U ∩ V)", "preimage(f, U) ∩ preimage(f, V)"
            for index, (label, a, b) in enumerate([("forward h", left, right), ("backward k", right, left)]):
                branch = branches[index]
                send(packet("textDocument/hover", 2 + index, textDocument=dict(uri=uri),
                            position=span(source, label)["start"]))
                answer = get()
                self.assertEqual(answer["id"], 2 + index)
                view = answer["result"]
                self.assertEqual(view["contents"]["value"], f"{label}\nx ∈ ({a}) → x ∈ ({b})")
                self.assertEqual(view["range"], location(source, *branch["inclusion"]["span"]))
                data = view["data"]
                self.assertEqual(data["revision"], sha256(source.encode()).hexdigest())
                self.assertEqual(data["snapshot"], event["params"]["snapshot"])
                self.assertEqual((data["from"], data["to"]), (a, b))
                self.assertEqual(data["branch"], branch["id"])
                self.assertEqual(data["premise"], branch["premise"])
                self.assertFalse(data["verified"])
                print(" ", view["contents"]["value"], view["range"])
            send(packet("shutdown", 4))
            self.assertIsNone(get()["result"])
            send(packet("exit"))

    def test_one_direction(self):
        for old, new, code in [
            ("  backward k\n    by construction firstOf(k), secondOf(k)\n", "", "syntax.invalid"),
            ("firstOf(k)", "firstOf(h)", "scope.unknown"),
            ("forward h", "forward x", "scope.duplicate"),
            ("by membership x", "by membership U", "scope.duplicate"),
        ]:
            self.assertIn(old, self.source)
            entry = preview(self.source.replace(old, new), accepted=False)
            self.assertEqual(entry["diagnostics"][0]["code"], code)
            print("  rejected", old.strip().splitlines()[0], "as", new or "missing", code)
        original = preview(self.source)["emission"]
        code = original["code"]
        first = code[:code.index("  · intro «k»")] + code[code.index("theorem «imageInclusion»"):]
        payload = encode({"module": original["module"], "code": first})
        refused = json.loads(command([PREVIEW, "library-import"], expected=2, payload=payload))
        self.assertEqual((refused["state"], refused["emission"]), ("rejected", None))
        output = self.reject_lean(first)
        self.assertIn("error: unsolved goals\ncase h.mpr", output)
        self.assertIn("⊢ x ∈ f ⁻¹' U ∩ f ⁻¹' V → x ∈ f ⁻¹' (U ∩ V)", output)
        print("  omitted reverse direction", output.splitlines()[-1])
