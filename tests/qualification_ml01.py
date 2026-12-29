"""Match conclusions in a read-only pinned environment, never by a proof name."""

from hashlib import sha256
import unittest

from tests.formal_audit import encode
from tests.formal_functions import mathlib_environment
from tests.formal_lookup import GROUP, LOGIC, NAMES, SETS, SOURCE, lookup, query
from tests.formal_reference import ROOT


# One-based lines in the public sample, followed by the actual type,
# universe parameters, instance slots and local proof arguments.
INDEX = [
    (LOGIC, 125, "Function.mt", "Not", "∀ {a b : Prop}, (a → b) → ¬b → ¬a", [], [], [2, 3]),
    (SETS, 192, "mem_of_mem_of_subset", "Membership.mem",
     "∀ {α : Type u} {x : α} {s t : Set α}, x ∈ s → s ⊆ t → x ∈ t", ["u"], [], [4, 5]),
    (GROUP, 202, "inv_unique", "Eq",
     "∀ {M : Type u_4} [inst : CommMonoid M] {x y z : M}, x * y = 1 → x * z = 1 → y = z",
     ["u_4"], [1], [5, 6]),
    (GROUP, 114, "mul_left_comm", "Eq",
     "∀ {G : Type u_3} [inst : CommSemigroup G] (a b c : G), a * (b * c) = b * (a * c)",
     ["u_3"], [1], []),
]


class Lookup(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        mathlib_environment()
        cls.reference = lookup()

    def test_catalog(self):
        self.assertEqual(self.reference["imports"], [LOGIC, SETS, GROUP])
        index = self.reference["index"]
        self.assertEqual([r["name"] for r in index], NAMES)
        for row, spec in zip(index, INDEX, strict=True):
            module, line, token, head, typ, levels, instances, premises = spec
            path = ".lake/packages/mathlib/" + module.replace(".", "/") + ".lean"
            self.assertEqual((row["module"], row["source"], row["head"]), (module, path, head))
            self.assertEqual((row["type"], row["universes"]), (typ, levels))
            self.assertEqual([b["index"] for b in row["binders"] if b["kind"] == "instance"], instances)
            self.assertEqual([b["index"] for b in row["binders"] if b["premise"]], premises)
            source = (ROOT / path).read_bytes()
            self.assertEqual(sha256(source).hexdigest(), row["sha256"])
            sel, extent = row["selection"], row["range"]
            a, b = sel["start"], sel["end"]
            self.assertEqual((a["line"], b["line"]), (line - 1, line - 1))
            self.assertLessEqual(extent["start"]["line"], a["line"])
            self.assertGreaterEqual(extent["end"]["line"], b["line"])
            raw = source.decode().splitlines()[line - 1].encode("utf-16-le")
            self.assertEqual(raw[2*a["character"]:2*b["character"]].decode("utf-16-le"), token)
            print(" ", row["name"], row["type"], instances, row["source"], row["sha256"], sel)

    def test_fresh_processes(self):
        first = encode(self.reference)
        for reply in (self.reference, lookup(), lookup()):
            actual = encode(reply)
            print("  canonical lookup sha256", sha256(actual).hexdigest())
            self.assertEqual(actual, first)
        nodes = {n["id"]: n for n in self.reference["mir"]["nodes"]}
        expected = [(0, "?logic"), (1, "?sets"), (3, "?exchange"), (2, "?inverse")]
        for goal, (index, token) in zip(self.reference["goals"], expected, strict=True):
            self.assertEqual((goal["work"], goal["exhausted"]), (4, False))
            hole = nodes[goal["hole"]]
            self.assertEqual(SOURCE.encode()[slice(*hole["span"])].decode(), token)
            self.assertEqual(nodes[goal["declaration"]]["name"], goal["name"])
            [candidate] = goal["candidates"]
            self.assertEqual(candidate["name"], NAMES[index])
            self.assertFalse(candidate["verified"])
            self.assertTrue(candidate["metaChecked"])
            self.assertEqual(candidate["universes"], ["u"] if index else [])
            self.assertEqual(candidate["remaining"], [])
            args = candidate["arguments"]
            self.assertEqual([a["local"] for a in args], list(range(len(goal["context"]))))
            for arg, local in zip(args, goal["context"], strict=True):
                binder = nodes[local["binder"]]
                self.assertEqual((binder["name"], local["name"]), (arg["value"], arg["value"]))
                self.assertEqual(nodes[local["argument"]]["kind"], "argument")
            print(" ", token, candidate["term"], candidate["universes"], len(args), "arguments")

    def test_limits_and_pins(self):
        for patch in ({"pin": "0" * 40}, {"budget": 4097}, {"index": []},
                      {"source": SOURCE.replace(GROUP, "Other.Group")}):
            bad = query(expected=2, **patch)
            self.assertNotIn("goals", bad)
            self.assertIn("error", bad)
            print("  rejected", bad["error"]["message"])
        self.assertIn("library.pin", query(pin="0" * 40, expected=2)["error"]["message"])
        cutoff = lookup(budget=2)
        self.assertEqual([[c["name"] for c in g["candidates"]] for g in cutoff["goals"]],
                         [[NAMES[0]], [NAMES[1]], [], []])
        for goal in cutoff["goals"]:
            self.assertTrue(goal["exhausted"])
            self.assertEqual(goal["work"], 2)

    def test_typed_conclusions(self):
        # Declaration names deliberately indicate the wrong answers.
        changed = SOURCE.replace("theorem exchange", "theorem wrongOrder").replace(
            "theorem contrapositive", "theorem exchange").replace("theorem inverseUnique", "theorem memberAgain")
        changed = changed.replace("b * (a * c)", "a * (c * b)").replace("  assume hz : x * z = 1\n", "")
        changed = changed.replace("assume sub : S ⊆ T", "assume sub : T ⊆ S")
        logic, member, exchange, unique = lookup(changed)["goals"]
        self.assertEqual([c["name"] for c in logic["candidates"]], [NAMES[0]])
        self.assertFalse(exchange["candidates"])
        for goal, name, slot in [(member, NAMES[1], 5), (unique, NAMES[2], 6)]:
            [match] = goal["candidates"]
            self.assertEqual((match["name"], match["remaining"]), (name, [slot]))
            self.assertFalse(match["metaChecked"])
            self.assertIsNone(match["term"])
            self.assertIsNone(match["arguments"][slot]["local"])
            print("  unresolved", name, match["arguments"][slot]["type"])
