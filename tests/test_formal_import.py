"""Controls for recovering lexical names and applications in the explicit form."""

from pathlib import Path
import tempfile
import unittest

from tests.test_formal_declarations import example, read
from tools.formal_declarations import Inventory
from tools.formal_import import Expressions, aliases, manuscript, universe
from tools.formal_projects import ANTHROPIC, OPENAI
from tools.recover_library import recover
from tools.specification import parse


def fixture():
    group = read(example())
    group.imports.append("Base")
    return group


class Manuscripts(unittest.TestCase):
    def test_imports_only_is_explicit(self):
        group = Inventory("Example", ["Init", "Init", "Original.A", "Original.B"], [], [])
        source = manuscript(group)
        self.assertEqual(source, "module Example\nimport Original.A\nimport Original.B\nimports only\n")
        self.assertEqual(parse(source).children[0].kind, "explicitModule")
        with self.assertRaisesRegex(ValueError, "supplied theorem"):
            manuscript(group, supplied=["Example.missing"])
        group.imports.append("Example")
        with self.assertRaisesRegex(ValueError, "Self import"):
            manuscript(group)

    def test_single_constructor_is_a_group(self):
        # A dependency-order fixture, without a kernel verdict. The
        # eliminator and the constructor are deliberately listed first.
        fields = example()[-1]
        name = ["Example", "Flag"]
        make = name + ["mk"]
        eliminate = name + ["rec"]
        family = dict(fields, name=name, display="Example.Flag", type=0,
                      content=["inductive", 0, [make]])
        ctor = dict(fields, name=make, display="Example.Flag.mk", type=1,
                    content=["constructor", name, 0])
        rec = dict(fields, name=eliminate, display="Example.Flag.rec", type=1,
                   parameters=[["u"]], content=["recursor", [name], [[make, 0, 2]], False])
        user = dict(fields, name=["Example", "flag"], display="Example.flag", type=1,
                    content=["definition", 2, 1])
        group = Inventory("Example", ["Init", "Init", "Base"],
                          [["sort", ["succ", 0]], ["constant", name, []], ["constant", make, []]],
                          [user, rec, ctor, family])
        text = manuscript(group)
        self.assertIn('family Flag as "Example.Flag" parameters 0', text)
        self.assertLess(text.index("constructor mk"), text.index("recursor rec"))
        self.assertLess(text.index("recursor rec"), text.index("define flag"))
        self.assertEqual(parse(text).children[0].kind, "explicitModule")
        family["parameters"] = [["v"]]
        with self.assertRaisesRegex(ValueError, "Unsupported family"):
            manuscript(group)
        ctor["parameters"] = [["v"]]
        with self.assertRaisesRegex(ValueError, "Unsupported family"):
            manuscript(group)
        rec["parameters"] = [["v"], ["u"]]
        with self.assertRaisesRegex(ValueError, "Unsupported family"):
            manuscript(group)
        rec["parameters"] = [["u"], ["v"]]
        poly = manuscript(group)
        self.assertIn('family Flag as "Example.Flag"{v} parameters 0', poly)
        self.assertEqual(parse(poly).children[0].kind, "explicitModule")
        rec["content"][2][0][0] = ["Other", "mk"]
        with self.assertRaisesRegex(ValueError, "Unsupported family"):
            manuscript(group)
        rec["content"][2][0][0] = make
        ctor["unsafe"] = True
        with self.assertRaisesRegex(ValueError, "Unsupported family"):
            manuscript(group)

    def test_distinguish_identically_typed_premises(self):
        group = fixture()
        source = manuscript(group)
        self.assertIn("∀ (A : Prop), ∀ (x : A), ∀ (y : A), A", source)
        self.assertIn("by (A : Prop) ↦ (x : A) ↦ (y : A) ↦ x\n", source)
        group.terms[7][-1] = 1
        changed = manuscript(group)
        self.assertEqual(changed, source.replace("↦ x\n", "↦ y\n"))
        for s in (source, changed):
            self.assertEqual(parse(s).children[0].kind, "explicitModule")

    def test_distinct_local_names(self):
        group = fixture()
        group.terms[8][1] = ["α"]
        group.terms[7][1] = ["α"]
        result = manuscript(group)
        self.assertIn('(alpha as "α" : A) ↦ (alpha_2 as "α" : A) ↦ alpha', result)
        parse(result)

    def test_two_different_scopes_use_the_same_abbreviation(self):
        b = "Lean.BinderInfo.default"
        terms = [["sort", 0], ["bound", 0], ["constant", ["F"], []], ["apply", 2, 1],
                 ["function", ["x"], b, 0, 3], ["function", ["y"], b, 0, 3]]
        exp = Expressions(terms, (4, 5), {("F",): "F"})
        self.assertEqual(list(exp.describe(4, "type")),
                         ["  abbreviate F_1(x) = F(x)", "  type (x : Prop) ↦ F_1(x)"])
        self.assertEqual(list(exp.describe(5, "value")), ["  value (y : Prop) ↦ F_1(y)"])

    def test_quoted_text_round_trips_without_becoming_an_identifier(self):
        source = Path("tests/formal/Literal.lath").read_text()
        self.assertEqual(parse(source).children[0].kind, "explicitModule")
        for value, literal in [("", '""'), ("123", '"123"'), ("ζ₀", '"ζ₀"'),
                               ('"term" \\ -- #check', r'"\"term\" \\ -- #check"')]:
            exp = Expressions([["string", value]], (0,), {})
            self.assertEqual(list(exp.describe(0, "value")), ["  value " + literal])
            parse(literal, "explicitHead")
        for value in ("raw\nline", "\t", "\0", "\ud800"):
            exp = Expressions([["string", value]], (0,), {})
            with self.assertRaisesRegex(ValueError, "Unsupported string literal"):
                list(exp.describe(0, "value"))

    def test_abbreviations_reserved_before_binders(self):
        # The value has lower DAG indices than the type. Its local F_1
        # would shadow an abbreviation emitted earlier in the manuscript.
        b = "Lean.BinderInfo.default"
        terms = [["sort", 0], ["bound", 0], ["function", ["F_1"], b, 0, 1],
                 ["apply", 2, 2], ["constant", ["F"], []], ["apply", 4, 0], ["apply", 5, 5]]
        exp = Expressions(terms, (6, 3), {("F",): "F"})
        self.assertEqual(list(exp.describe(6, "type"))[0], "  abbreviate F_1 = F(Prop)")
        self.assertEqual(list(exp.describe(3, "value"))[0],
                         '  abbreviate map_1 = (F_1_2 as "F_1" : Prop) ↦ F_1_2')

    def test_recursion_only_via_the_checked_parent(self):
        parent = dict(fixture().declarations[0], type=1, content=["definition", 0, 1])
        child = dict(parent, name=[*parent["name"], "_unsafe_rec"], partial=True,
                     display=parent["display"] + "._unsafe_rec", content=["definition", 2, "opaque"])
        group = Inventory("Example", ["Init", "Init", "Base"],
                          [["sort", 0], ["sort", ["succ", 0]], ["constant", child["name"], []]],
                          [child, parent])
        source = manuscript(group)
        self.assertTrue(source.endswith("  value first\nend\n"))
        self.assertLess(source.index('as "Example.first"'), source.index('as "Example.first._unsafe_rec"'))
        parse(source)
        child["type"] = 0
        with self.assertRaisesRegex(ValueError, "Partial"):
            manuscript(group)
        child["type"] = 1
        group.declarations.append(dict(parent, display="Extra", name=["Extra"], content=["theorem", 2]))
        with self.assertRaisesRegex(ValueError, "evaluation code"):
            manuscript(group)

    def test_reject_unrepresentable_and_unsafe_inputs(self):
        for name in ("sorryAx", "a.b", "id\nimport Bad", "32"):
            group = fixture()
            group.declarations[0]["name"] = [name]
            with self.assertRaisesRegex(ValueError, "Unsupported name"):
                manuscript(group)
        for flag in ("unsafe", "partial"):
            group = fixture()
            group.declarations[0][flag] = True
            with self.assertRaisesRegex(ValueError, "declaration"):
                manuscript(group)
        group = fixture()
        group.imports.append("Bad\nimport Other")
        with self.assertRaisesRegex(ValueError, "Invalid module"):
            manuscript(group)

    def test_separate_proof_stays_an_obligation(self):
        group = fixture()
        first = group.declarations[0]
        with self.assertRaisesRegex(ValueError, "invalid supplied"):
            manuscript(group, supplied=["Example.absent"])
        group.terms.append(["constant", first["name"], []])
        group.declarations.append(dict(first, name=["Second"], display="Second",
                                       content=["theorem", 10]))
        result = manuscript(group, supplied=["Example.first"])
        self.assertIn('use "Example.first" as first', result)
        self.assertNotIn("theorem first", result)
        self.assertIn("by first", result)
        parse(result)

    def test_recovery_rejects_cross_project_or_changed_data(self):
        with tempfile.TemporaryDirectory() as d:
            source = Path(d) / "Records.jsonl"
            source.write_text("[]\n")
            output = Path(d) / "Drafts"
            with self.assertRaisesRegex(ValueError, "distinct supporting"):
                recover(ANTHROPIC, source, [OPENAI.library[0]], [], output)
            with self.assertRaisesRegex(ValueError, "declarations have changed"):
                recover(OPENAI, source, OPENAI.library[:1], [], output)
            self.assertFalse(output.exists())

    def test_names_and_levels(self):
        names = aliases([("A", "x")], {("B", "x"), ("A", "a"), ("A", "exact")})
        self.assertEqual(len(set(names.values())), 4)
        self.assertNotIn("exact", names.values())
        self.assertEqual(universe(["imax", ["succ", ["param", ["u"]]], ["max", ["succ", 0], 0]]),
                         "dependentMax(higher(u), max(1, 0))")
