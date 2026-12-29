"""Public source-selection and substitution controls for the zeta entry point."""

from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from tests.formal_origins import effective_modules
from tests.formal_large import build_fresh, collect_setups
from tests.formal_nonvanishing import CHARACTER, CHARACTER_NAME, IMPORTS, ZETA, combine
from tools.formal_nonvanishing import (CHALLENGE, EXCLUDED, ROOT, SOLUTION, TARGET,
                                       closure, fingerprint, select)
from tools.formal_projects import OPENAI, blobs, git


class NonvanishingSources(unittest.TestCase):
    def test_only_attested_private_equation_helpers(self):
        name, helper = "lower.eq_def", "lower.match_1.splitter"
        left, right = ("_private." + m + ".0." + helper for m in ("Left", "Right"))
        original = [
            dict(module="Left", owned=[left, name], copies=[], splitters=[]),
            dict(module="Right", owned=[right], copies=[[name, "Left"]],
                 splitters=[[name, helper]]),
        ]
        raw = {"Left": {"declarations": [name, left]}, "Right": {"declarations": [name, right]}}

        def check(records, **kwargs):
            return effective_modules(raw, map(json.dumps, records), [], {}, **kwargs)

        _, report = check(original, splitters=True)
        self.assertEqual(report["splitters"], [("Right", name, helper)])
        with self.assertRaisesRegex(ValueError, "Invalid origin"):
            check(original)
        for invalid in ([[name, "lower.match_2.splitter"]], [[name, helper]] * 2,
                        [[left, helper]], [["other.eq_def", helper]], [[name, "other"]],
                        [[name]], None):
            with self.subTest(helpers=invalid), self.assertRaises(ValueError):
                records = deepcopy(original)
                records[1]["splitters"] = invalid
                check(records, splitters=True)

    def test_namespace_pair(self):
        def part(manuscript, ns, header="import A"):
            code = f"{header}\nnamespace {ns}\ntheorem t := α\nend {ns}\n"
            return manuscript, dict(module=SOLUTION, imports=IMPORTS, names=manuscript.claims,
                                    code=code)

        a, b = part(CHARACTER, "OAI.DirichletCharacter"), part(ZETA, "OAI")
        data, spans = combine([a, b])
        self.assertEqual(data, (a[1]["code"] + b[1]["code"].removeprefix("import A\n")).encode())
        for target, pair in [(CHARACTER_NAME, a), (TARGET, b)]:
            start, stop = spans[target]
            self.assertEqual(b"import A\n" + data[start:stop], pair[1]["code"].encode())
        for parts in ([a], [b], [b, a], [a, a], [a, part(ZETA, "OAI", "import Solution")],
                      [a, (ZETA, dict(b[1], names=[CHARACTER_NAME]))],
                      [a, (ZETA, dict(b[1], code=b[1]["code"].split("end")[0]))]):
            with self.subTest(parts=parts), self.assertRaises(ValueError):
                combine(parts)

    def test_inventory(self):
        foundation = ROOT + ".Foundation"
        graph = {SOLUTION: ["Init", "Init", foundation], foundation: ["Mathlib.Analysis.Complex.Basic"],
                 CHALLENGE: ["Init", "Init", "Mathlib"], **{n: [] for n in EXCLUDED}}
        self.assertEqual(closure(graph), {k: graph[k] for k in (SOLUTION, foundation)})
        self.assertNotIn(TARGET, OPENAI.targets)
        with self.assertRaisesRegex(ValueError, "Wrong nonvanishing project"):
            select(OPENAI, graph)
        for name in (CHALLENGE, OPENAI.solution, ROOT + ".Absent", "MathlibOther",
                     "PrimeNumberTheoremAnd.Other", "RellichKondrachov.Unknown"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unreviewed import"):
                closure({**graph, foundation: [name]})
        self.assertNotEqual(fingerprint(graph), fingerprint({**graph, SOLUTION: ["Init", foundation]}))
        self.assertNotEqual(fingerprint(graph), fingerprint({**graph, SOLUTION: [foundation, "Init", "Init"]}))

    def test_temporary_setup_lifetime(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp).resolve()
            build = path / ".lake/build"
            folder = build / "lib/lean/Scale"
            folder.mkdir(parents=True)
            ir = build / "ir/Scale"
            ir.mkdir(parents=True)
            pending = {"Scale/Transient"}
            data = ir / "Transient.setup.json"
            other = ir / "Foreign.setup.json"
            data.write_text("transient")
            other.write_text("outside")
            for name in ("Transient", "Foreign"):
                (folder / (name + ".olean")).write_bytes(b"object")
            collect_setups(path, pending)
            self.assertTrue(data.exists())
            for name in ("Transient", "Foreign"):
                (folder / (name + ".trace")).write_text("trace")
            collect_setups(path, pending)
            self.assertFalse(pending)
            self.assertFalse(data.exists())
            self.assertEqual(other.read_text(), "outside")
            self.assertEqual((folder / "Transient.olean").read_bytes(), b"object")
            data.symlink_to(other)
            with self.assertRaisesRegex(ValueError, "Foreign setup input"):
                collect_setups(path, {"Scale/Transient"})
            self.assertTrue(data.is_symlink())
            with self.assertRaisesRegex(ValueError, "Stale build root"):
                build_fresh(OPENAI, path, {}, [], None)

    def test_blobs(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            git(repo, "init", "-q")
            (repo / "lean").mkdir()
            expected = {"file name": b"b\x00\xff\r\n", "empty": b"", "x": "ℂ".encode()}
            for name, raw in expected.items():
                (repo / "lean" / name).write_bytes(raw)
            git(repo, "add", "lean")
            revision = git(repo, "write-tree").decode().strip()
            (repo / "lean/x").write_text("changed")
            self.assertEqual(dict(blobs(repo, revision, "lean", list(expected))), expected)
            for group in ([], ["x", "x"], ["empty", "bad\nx"], ["missing"], ["x", "../lean"]):
                with self.subTest(group=group), self.assertRaises(ValueError):
                    list(blobs(repo, revision, "lean", group))
