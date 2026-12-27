"""Controls for the external typed-declaration inventory."""

from io import StringIO
import json
import unittest

from tools.formal_declarations import inventories


def header():
    return {"module": "Example", "count": 1, "imports": ["Init", "Init"]}


def example():
    # Every A : Prop, x : A, y : A has x : A. Changing the witness
    # to y remains well-typed, but must change the proof evidence.
    explicit = "Lean.BinderInfo.default"
    return [
        header(), ["sort", 0], ["bound", 0], ["bound", 1], ["bound", 2],
        ["forall", ["y"], explicit, 2, 3],
        ["forall", ["x"], explicit, 1, 4],
        ["forall", ["A"], explicit, 0, 5],
        ["function", ["y"], explicit, 2, 2],
        ["function", ["x"], explicit, 1, 7],
        ["function", ["A"], explicit, 0, 8],
        {"name": ["Example", "first"], "display": "Example.first", "parameters": [],
         "statement": "∀ A : Prop, A → A → A", "content": ["theorem", 9], "type": 6,
         "instance": None, "simp": False, "reducibility": "semireducible",
         "protected": False, "unsafe": False, "partial": False},
    ]


def read(data):
    source = StringIO("".join(json.dumps(x) + "\n" for x in data))
    group, = inventories(source, ["Example"])
    return group


def record(data):
    return read(data).inspect()["Example.first"]


class DeclarationTests(unittest.TestCase):
    def test_names_sharing_and_bound_variables(self):
        data = example()
        before = record(data)
        data[8][1] = ["z"]
        self.assertEqual(record(data), before)
        data[8][-1] = 1
        after = record(data)
        self.assertEqual(before["type"], after["type"])
        self.assertNotEqual(before["values"], after["values"])
        data[8][-1] = 2
        data.insert(-1, data[-2])
        data[-1]["content"][1] = 10
        data[0]["count"] = 2
        data.append(dict(data[-1], name=["second"], display="second", content=["theorem", 9]))
        self.assertEqual(record(data), before)

    def test_visibility_and_application_order(self):
        data = example()
        before = record(data)
        data[5][2] = "Lean.BinderInfo.implicit"
        self.assertNotEqual(before["type"], record(data)["type"])
        data.insert(-1, ["constant", ["Example", "f"], []])
        data.insert(-1, ["apply", 10, 9])
        data[-1]["content"] = ["definition", 11, "abbrev"]
        group = read(data)
        self.assertEqual(group.dependencies(data[-1]), {("Example", "f")})
        ordered = record(data)
        data[-2] = ["apply", 9, 10]
        self.assertNotEqual(ordered["values"], record(data)["values"])

    def test_levels_indices_and_recursor_rules(self):
        data = example()
        data[1][1] = ["max", ["param", ["u"]], ["imax", 0, ["succ", 0]]]
        with self.assertRaisesRegex(ValueError, "Open"):
            record(data)
        data[-1]["parameters"] = [["u"]]
        data[-1]["content"] = ["recursor", [["F"]], [[["F", "make"], 1, 9]], False]
        data.insert(-1, ["project", ["T"], 0, 9])
        data[-1]["content"][2][0][2] = 10
        group = read(data)
        self.assertEqual(group.dependencies(data[-1]), {("F",), ("F", "make"), ("T",)})
        before = record(data)
        data[-2][2] = 1
        self.assertNotEqual(before["values"], record(data)["values"])

    def test_incomplete_and_malformed(self):
        for index, bad in ((0, dict(header(), module="Wrong")), (0, dict(header(), count=2)),
                           (2, ["bound", 3]), (3, ["bound", False]), (3, ["unknown", 2]),
                           (2, ["constant", [], []]), (5, ["apply", 4, 3]),
                           (1, ["sort", ["mvar", ["u"]]]), (9, ["apply", 1, 13]),
                           (-1, dict(example()[-1], content=["axiom"])),
                           (-1, dict(example()[-1], content=["theorem"])),
                           (-1, dict(example()[-1], type=True))):
            data = example()
            data[index] = bad
            with self.subTest(index=index, bad=bad), self.assertRaises(ValueError):
                record(data)
        data = example()
        data.insert(-1, ["sort", 0])
        with self.assertRaisesRegex(ValueError, "Unattached"):
            record(data)
        with self.assertRaisesRegex(ValueError, "trailing"):
            read(example() + [header()])

    def test_partial_and_unsafe_are_visible(self):
        data = example()
        for k in ("unsafe", "partial", "simp", "protected"):
            before = record(data)
            data[-1][k] = True
            self.assertNotEqual(before, record(data))
        data[0]["count"] += 1
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            read(data + [data[-1]]).inspect()
