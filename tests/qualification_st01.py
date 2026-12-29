"""ST01 • Observe the domain, element, membership and witness at each endpoint."""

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
from tests.qualification_editor import channel
from tests.qualification_h02 import packet, span


EXAMPLE = ROOT / "docs/milestones/SetMaps.lath"
WITNESS = ROOT / "tests/formal/Choose.lath"
OUTSIDE = ROOT / "tests/formal/Outside.lean"
EXPECTED = {
    "Examples.image": "definition", "Examples.preimage": "definition",
    "Examples.imageDefinition": "theorem", "Examples.preimageDefinition": "theorem",
    "Examples.sendMember": "theorem", "Examples.findWitness": "theorem",
    "Examples.pullMembership": "theorem",
}


def after(graph, count, kind):
    """Skip the known binder prefix and retain all explicit operands below it."""
    index = graph["root"]
    for _ in range(count):
        node = graph["nodes"][index]
        if node["kind"] != kind:
            raise ValueError("Changed binder prefix")
        index = node["body"]
    return explicit_tree(dict(graph, root=index))


class SetMaps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = environment()
        cls.source = EXAMPLE.read_text(encoding="utf-8")
        cls.reference = EXAMPLE.with_suffix(".lean").read_text(encoding="utf-8")

    def test_checked_terms(self):
        rows = inspect(self.reference, EXPECTED, (), environment=self.env)
        image = rows["Examples.image"]
        preimage = rows["Examples.preimage"]
        # Under A, B and f the input set uses A. Under the additional
        # binder S the result uses B. Preimage reverses these two roles.
        self.assertEqual(after(image["typeExpr"], 3, "forall"), ["forall", ["Set", 2], ["Set", 2]])
        self.assertEqual(after(preimage["typeExpr"], 3, "forall"), ["forall", ["Set", 1], ["Set", 3]])
        self.assertEqual(after(image["bodyExpr"], 4, "lambda"), [
            "lambda", 2, ["Exists", ["lambda", 4,
                ["And", ["Membership.mem", 2, 0], ["Eq", [3, 0], 1]]]]])
        self.assertEqual(after(preimage["bodyExpr"], 4, "lambda"),
                         ["lambda", 3, ["Membership.mem", 1, [2, 0]]])
        for name in ("image", "preimage"):
            lemma = rows["Examples." + name + "Definition"]
            self.assertEqual(after(lemma["typeExpr"], 4, "forall"),
                             ["Eq", ["Examples." + name, 1, 0], ["Set." + name, 1, 0]])
        send = rows["Examples.sendMember"]
        self.assertEqual(after(send["typeExpr"], 4, "forall"), [
            "forall", 3, ["forall", ["Membership.mem", 1, 0],
                          ["Membership.mem", ["Examples.image", 3, 2], [3, 1]]]])
        self.assertEqual(after(send["bodyExpr"], 6, "lambda"),
                         ["Exists.intro", 1, ["And.intro", 0, ["Eq.refl", [3, 1]]]])
        find = rows["Examples.findWitness"]
        self.assertEqual(after(find["typeExpr"], 6, "forall"),
                         ["Exists", ["lambda", 5, ["And", ["Membership.mem", 3, 0], ["Eq", [4, 0], 2]]]])
        pull = rows["Examples.pullMembership"]
        self.assertEqual(after(pull["bodyExpr"], 8, "lambda"), [2, 1, 0])
        initial = preview(self.source)
        self.assertEqual(initial["emission"]["names"], list(EXPECTED))
        for result in (initial, recover(initial["emission"])):
            generated = inspect(result["emission"]["code"], EXPECTED, (), environment=self.env)
            for name in EXPECTED:
                self.assertEqual(generated[name]["levelParams"], ["u", "v"])
                self.assertEqual(generated[name]["axioms"], [])
                self.assertEqual(summarize(generated[name]), summarize(rows[name]))
        print("  both definitions coincide with Mathlib, x and its membership survive the round trip")

    def test_changed_membership(self):
        out = preview(self.source)["emission"]
        for old, new in [
            ("(«x» ∈ «S») ∧", "(«x» ∈ «S») →"),
            ("(«x» ∈ «S») →", "(«x» ∈ «S») ∧"),
            ("(«x» ∈ «S») ∧", "(«y» ∈ «S») ∧"),
        ]:
            foreign = out["code"].replace(old, new)
            self.assertNotEqual(out["code"], foreign)
            payload = encode({"module": out["module"], "code": foreign})
            rejected = json.loads(command([PREVIEW, "library-import"], expected=2, payload=payload))
            self.assertEqual((rejected["state"], rejected["emission"]), ("rejected", None))
            self.assertEqual(rejected["diagnostics"][0]["code"], "library.unsupported")
            print("  reader refused", new)
        for old, new, code in [
            ("∃ x ∈ S", "∃ x ∈ x", "scope.unknown"),
            ("∀ x ∈ S", "∀ S ∈ S", "scope.duplicate"),
            ("by h\nend", "by x\nend", "scope.unknown"),
        ]:
            [issue] = preview(self.source.replace(old, new), accepted=False)["diagnostics"]
            self.assertEqual(issue["code"], code)
            print("  rejected", new.strip().splitlines()[0], code, issue["span"])

    def test_editor_expansion(self):
        uri = "file:///SetMaps.lath"
        source = ("-- 𝔸\n" + self.source).replace("\n", "\r\n")
        with channel(self, "lsp") as (send, get):
            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            for version, query, expanded in [
                (1, "∃ x ∈ S, f(x) = y", "∃ x, (x ∈ S) ∧ (f(x) = y)"),
                (2, "∀ x ∈ U, f(x) ∈ image(f, U)", "∀ x, (x ∈ U) → (f(x) ∈ image(f, U))"),
            ]:
                if version == 2:
                    source = source.replace(" S ", " U ").replace(" S,", " U,").replace(", S)", ", U)")
                    send(packet("textDocument/didChange", textDocument=dict(uri=uri, version=version),
                                contentChanges=[dict(text=source)]))
                for phase in ("unchecked", "checking", "rejected"):
                    status = get()
                    self.assertEqual((status["method"], status["params"]["state"]), ("$/lath/status", phase))
                    self.assertFalse(status["params"]["verified"])
                published = get()
                self.assertEqual(published["method"], "textDocument/publishDiagnostics")
                data = published["params"]
                self.assertEqual([d["code"] for d in data["diagnostics"]], ["module.environment"])
                region = span(source, query)
                send(packet("textDocument/hover", version + 1, textDocument=dict(uri=uri),
                            position=region["start"]))
                reply = get()
                self.assertEqual(reply["id"], version + 1)
                view = reply["result"]
                self.assertEqual(view["range"], region)
                self.assertEqual(view["contents"], {"kind": "plaintext", "value": expanded})
                self.assertEqual(view["data"]["version"], version)
                self.assertEqual(view["data"]["revision"], sha256(source.encode()).hexdigest())
                self.assertEqual(view["data"]["snapshot"], data["snapshot"])
                self.assertFalse(view["data"]["verified"])
                self.assertEqual(view["data"]["membership"], "x ∈ S" if version == 1 else "x ∈ U")
                print("  standalone view", version, region, expanded)
            send(packet("shutdown", 4))
            self.assertIsNone(get()["result"])
            send(packet("exit"))

    def test_outside_witness(self):
        valid = WITNESS.read_text(encoding="utf-8")
        wrong = valid.replace("x = 1", "x = 2").replace(
            "construction 1, reflexive(1), reflexive(1)", "construction 2, reflexive(1), reflexive(2)")
        for source, status in [(valid, 0), (wrong, 1)]:
            out = preview(source)["emission"]
            for candidate in (out, recover(out)["emission"]):
                proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=candidate["code"],
                                      text=True, env=self.env, capture_output=True, timeout=120)
                self.assertEqual(proc.returncode, status)
                if status:
                    self.assertIn("error: application type mismatch", proc.stdout)
                    self.assertIn("1 = 1 : Prop\nbut is expected to have type\n  2 ∈ {1} : Prop", proc.stdout)
                    print("  membership rejected", *proc.stdout.splitlines()[-3:])
        subprocess.run(["lean", "-DwarningAsError=true", OUTSIDE], check=True, env=self.env, timeout=120)
        print("  two is outside both the singleton and its image under identity")
