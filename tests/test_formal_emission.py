"""A successful compiler exit alone cannot admit Lean commands or substitute inputs."""

from copy import deepcopy
import json
import unittest
from unittest.mock import patch

from tests.formal_emission import BACKEND, reference_library, roster, validate
from tools.formal_projects import ANTHROPIC, OPENAI, digest


def fixture():
    source = "module X\nα"
    reference = {"modules": {"X": {"imports": ["Init", "Init", "Example.Core"]}},
                 "declarations": {"lemma": {"module": "X"}, "calculation": {"module": "X"}}}
    mir = dict(format="lath.mir.explicitArguments", version=1, grammar=1, unit="X", verified=False,
               revision=digest(source.encode()), header=[0, 8], declarations=[["theorem", "lemma"]],
               declarationOrigins=[[9, 11]], termOrigins=[[9, 11]], expressions=[["sort", 0]],
               levels=[0])
    contents = json.dumps('[[0],[["sort",0]],[["theorem","lemma"]]]')
    code = "import «Example».«Core»\n" + BACKEND.read_text().replace("__LATH_ARGUMENTS__", contents)
    result = dict(state="pending", verified=False, complete=True, diagnostics=[], mir=mir,
                  emission=dict(module="X", names=["lemma"], imports=["Example.Core"], code=code))
    return source, result, reference


class Emission(unittest.TestCase):
    def test_reference_and_current_observers(self):
        for project in (ANTHROPIC, OPENAI):
            with self.subTest(project=project.task):
                record, _ = reference_library(project)
                self.assertEqual(record["upstream"], project.revision)
                with patch("tests.formal_emission.audit_source", return_value="import Other"):
                    with self.assertRaisesRegex(ValueError, "Unmatched inventory observer"):
                        reference_library(project)

    def test_empty_module_requires_independent_reference_and_source(self):
        source = "module X\nimport Example.Core\nimports only\n"
        _, result, reference = fixture()
        result["mir"].update(version=3, extensions={"explicitImports": 1},
                             revision=digest(source.encode()), header=[0, len(source)], levels=[],
                             declarations=[], declarationOrigins=[], expressions=[], termOrigins=[])
        header = "import «Example».«Core»\n"
        result["emission"].update(names=[], code=header)
        with self.assertRaisesRegex(ValueError, "roster"):
            validate(source, result, "X", reference, [])
        reference["declarations"] = {}
        with self.assertRaisesRegex(ValueError, "roster"):
            validate(source, result, "X", reference, [])
        reference["modules"]["X"]["count"] = 0
        self.assertEqual(validate(source, result, "X", reference, []), (header, ""))
        changed = source.replace("Example.Core", "Other.Hidden")
        forged = deepcopy(result)
        forged["mir"]["revision"] = digest(changed.encode())
        with self.assertRaisesRegex(ValueError, "Changed imports-only"):
            validate(changed, forged, "X", reference, [])
        result["emission"]["code"] += "axiom missing : False\n"
        with self.assertRaisesRegex(ValueError, "Unexpected command"):
            validate(source, result, "X", reference, [])

    def test_generated_names_require_distinct_source_ranges(self):
        data = b"Point pair eliminate"
        family = dict(declaration=0, names=["P", "P.mk", "P.rec"],
                      origins=[[0, 5], [6, 10], [11, 20]])
        mir = dict(version=2, extensions={"explicitFamilies": 1}, families=[family],
                   declarations=[["family", "P", []]], declarationOrigins=[[0, 20]],
                   expressions=[], termOrigins=[])
        self.assertEqual(roster(data, mir), family["names"])
        poly = dict(mir, declarations=[["family", "P", ["v"]]])
        with self.assertRaisesRegex(ValueError, "term grammar"):
            roster(data, poly)
        poly["extensions"] = {"explicitFamilies": 2}
        self.assertEqual(roster(data, poly), family["names"])
        for invalid in (dict(family, names=["P", "P.mk", "P.fake"]),
                        dict(family, origins=[[0, 5], [0, 5], [11, 20]]),
                        dict(family, declaration=1)):
            with self.assertRaises(ValueError):
                roster(data, dict(mir, families=[invalid]))
        with self.assertRaises(ValueError):
            roster(data, dict(mir, version=1))

    def test_string_origin_and_extension_are_mandatory(self):
        value = 'ζ₀ "term" \\ -- #check'
        data = json.dumps(value, ensure_ascii=False).encode()
        mir = dict(version=4, extensions={"explicitStrings": 1},
                   declarations=[["definition", "label"]], expressions=[["string", value]],
                   termOrigins=[[0, len(data)]])
        self.assertEqual(roster(data, mir), ["label"])
        for changed in (dict(mir, version=1), dict(mir, extensions={}),
                        dict(mir, expressions=[["string", "ζ"]]),
                        dict(mir, termOrigins=[[1, len(data)]])):
            with self.assertRaises(ValueError):
                roster(data, changed)

    def test_foreign_command_or_reordered_payload(self):
        source, result, ref = fixture()
        header, body = validate(source, result, "X", ref, ["calculation"])
        self.assertEqual(header + body, result["emission"]["code"])
        for before, after in (("run_meta", "#eval 1\nrun_meta"), ("[0]", "[1]"),
                              ("«Example»", "«Original»"), ("", "-- extra\n")):
            foreign = deepcopy(result)
            foreign["emission"]["code"] = (header + body).replace(before, after, 1)
            with self.assertRaisesRegex(ValueError, "Unaccounted emission"):
                validate(source, foreign, "X", ref, ["calculation"])

    def test_missing_names_and_correspondence(self):
        source, result, ref = fixture()
        for supplied in ([], ["lemma"], ["foreign"]):
            with self.assertRaisesRegex(ValueError, "roster"):
                validate(source, result, "X", ref, supplied)
        for field, value in (("revision", "other"), ("verified", True), ("declarationOrigins", []),
                             ("termOrigins", [[9, 10]]), ("header", [0, 1000])):
            bad = deepcopy(result)
            bad["mir"][field] = value
            with self.assertRaises(ValueError):
                validate(source, bad, "X", ref, ["calculation"])
        result["emission"]["imports"].append("Original")
        with self.assertRaisesRegex(ValueError, "Foreign explicit import"):
            validate(source, result, "X", ref, ["calculation"])
