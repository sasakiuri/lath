"""Public source-selection and substitution controls for the zeta entry point."""

from pathlib import Path
import tempfile
import unittest

from tests.formal_nonvanishing import CHARACTER, CHARACTER_NAME, IMPORTS, ZETA, combine
from tools.formal_nonvanishing import (CHALLENGE, EXCLUDED, ROOT, SOLUTION, TARGET,
                                       closure, fingerprint, select)
from tools.formal_projects import OPENAI, blobs, git


class NonvanishingSources(unittest.TestCase):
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
