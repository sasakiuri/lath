"""Public v2 source graph qualification. No scored or private manuscripts."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib
import unittest

from tools.spec_catalog import METHODS, method_source
from tools.spec_mir import encode, export, validate
from tools.specification import DIRECTORY, GRAMMAR, PAIRS


ROOT = DIRECTORY.parents[1]
CASES = {r["name"]: r for r in tomllib.loads((DIRECTORY / "judgments.toml").read_text())["case"]}


def manuscript(name, mutate=False):
    row = CASES[name]
    if mutate:
        return row["source"].replace(row["original"], row["mutation"])
    return row["source"]


def examples():
    for directory in ("examples", "benchmarks/fixtures/explicit"):
        for path in sorted((ROOT / directory).rglob("*.lath")):
            yield str(path.relative_to(ROOT)), path.read_bytes().decode()
    for name in CASES:
        for mutate in (False, True):
            yield f"case:{name}:{mutate}", manuscript(name, mutate)
    for phrase in METHODS:
        for mutate in (False, True):
            yield f"method:{phrase}:{mutate}", method_source(phrase, reject=mutate)


def corpus_hash():
    result = hashlib.sha256()
    for name, pair in PAIRS.items():
        for source in pair:
            result.update(encode(export(source, name)))
    for name, source in examples():
        result.update(encode(export(source, unit=name)))
    return result.hexdigest()


def select(graph, kind, **fields):
    return [row for row in graph["nodes"] if row["kind"] == kind
            and all(row.get(k) == v for k, v in fields.items())]


def targets(graph, owner, role):
    refs = {n["id"]: n for n in graph["nodes"] + graph["syntax"]}
    return [refs[e["to"]] for e in graph["edges"]
            if e["from"] == owner["id"] and e["role"] == role]


class MirTests(unittest.TestCase):
    def check_graph(self, source, production="document", unit="Main"):
        graph = export(source, production, unit=unit)
        validate(json.loads(encode(graph)), source, production, unit=unit)
        self.assertIs(graph["verified"], False)
        self.assertEqual((graph["version"], graph["edgeVersion"]), (2, 1))
        self.assertEqual("".join(t["text"] for t in graph["tokens"]), source)
        data = source.encode()
        self.assertEqual(graph["revision"], hashlib.sha256(data).hexdigest())
        # Independently check every recorded range, the lossless partition,
        # the ordered containment tree and all origins, even on rejections.
        end = 0
        for token in graph["tokens"]:
            start, stop = token["span"]
            self.assertEqual(start, end)
            self.assertGreater(stop, end)
            self.assertEqual(data[start:stop], token["text"].encode())
            end = stop
        self.assertEqual(end, len(data))
        tree = {record["id"]: record for record in graph["syntax"]}
        consumed = set()
        for node in graph["syntax"]:
            start, stop = node["span"]
            self.assertTrue(0 <= start <= stop <= len(data))
            data[start:stop].decode()
            for child in node["children"]:
                self.assertNotIn(child, consumed)
                consumed.add(child)
                a, b = tree[child]["span"]
                self.assertTrue(start <= a <= b <= stop)
                start = b
        self.assertEqual(set(tree) - consumed, {"syntax"})
        for node in graph["nodes"]:
            if node["kind"] != "structure":
                self.assertEqual(targets(graph, node, "origin"), [tree[node["origin"]]])
        return graph

    def test_all_productions(self):
        self.assertEqual(PAIRS.keys(), GRAMMAR.keys())
        self.assertEqual(len(GRAMMAR), 86 + 5 + 29 + 22 + 3 + 3)  # Families and directed substitutions.
        for name, (good, bad) in PAIRS.items():
            with self.subTest(name=name):
                graph = self.check_graph(good, name)
                self.assertEqual(graph["syntax"][0]["kind"], name)
                self.assertEqual(graph["errors"], [])
                rejected = self.check_graph(bad, name)
                self.assertEqual(rejected["errors"], ["syntax.invalid"])
                self.assertEqual(rejected["nodes"], [])
                self.assertEqual(rejected["edges"], [])

    def test_binders_and_scope(self):
        graph = self.check_graph(manuscript("positiveImage"))
        self.assertEqual([(n["name"], n["type"]) for n in select(graph, "binder", role="parameter")],
                         [("A", "Set ℝ"), ("B", "Set ℝ"), ("f", "ℝ → ℝ")])
        x, = select(graph, "binder", name="x")
        take, = select(graph, "step", form="take")
        self.assertEqual(targets(graph, take, "instantiates"), [x])
        refs = select(graph, "expression", value="x")
        self.assertTrue(refs)
        for ref in refs:
            self.assertEqual(targets(graph, ref, "refers"), [x])
        inside, = select(graph, "reason", value="inclusion subset member")
        self.assertEqual([n["name"] for n in targets(graph, inside, "uses")], ["subset", "member"])
        capture = self.check_graph(manuscript("capture", True))
        self.assertEqual([n["name"] for n in select(capture, "binder", status="invalid")], ["x"])
        leak = self.check_graph(manuscript("branchLeak", True))
        self.assertEqual([n["name"] for n in select(leak, "use", status="unknown")], ["p"])
        early = self.check_graph(manuscript("prematureWitness", True))
        self.assertTrue(select(early, "expression", value="x", status="unknown"))
        induction = self.check_graph(manuscript("induction"))
        base, step = select(induction, "step", form="by")
        self.assertEqual(targets(induction, base, "context"), [])
        self.assertEqual([n["name"] for n in targets(induction, step, "context")], ["k", "prior"])
        for quantifier, action in [("∀", "take n"), ("∃", "choose n = 0")]:
            graph = self.check_graph(f"lemma t\nshow {quantifier} n : ℕ, n = n\nproof\n"
                                     f"have n : (0 : ℕ) = 0 by reflexivity\n{action}\nby reflexivity\nend")
            conflict, = select(graph, "step", status="invalid")
            self.assertEqual(conflict["form"], action.split()[0])
            live, = targets(graph, conflict, "context")
            self.assertEqual((live["name"], live["role"]), ("n", "fact"))
        earlier = ("lemma existsFact\nshow ∃ n : ℕ, n = n\nproof\nchoose n = 0\nby reflexivity\nend\n"
                   "lemma test\nshow ∃ m : ℕ, m = m\nproof\nobtain x, h from existsFact\n"
                   "choose x\nby h\nend")
        graph = self.check_graph(earlier)
        witness, = select(graph, "binder", role="witness")
        self.assertEqual((witness["name"], witness["type"], witness["status"]), ("x", "ℕ", "resolved"))
        open_claim = self.check_graph(earlier.replace("lemma existsFact", "lemma existsFact\nlet z ∈ ℕ"))
        self.assertTrue(select(open_claim, "binder", role="witness", status="unknown"))

    def test_coverage_and_identity(self):
        source = manuscript("capture")
        original = self.check_graph(source)
        revised = self.check_graph(
            '-- ∀ 🎓\r\n\ttitle "A -- B"\r\n\r\n' +
            source.replace(" x", " renamed").replace("\n", "  \r\n").rstrip()
        )
        self.assertNotEqual(original["revision"], revised["revision"])
        for kind in ("declaration", "binder", "expression", "step"):
            keys = [n["id"] for n in select(original, kind)]
            self.assertTrue(keys)
            self.assertEqual(keys, [n["id"] for n in select(revised, kind)])
        invalid = self.check_graph(source + "☎\t\r\n")
        self.assertTrue(invalid["errors"])
        self.assertEqual(invalid["tokens"][-1]["kind"], "invalid")
        with self.assertRaises(ValueError):
            validate(original, source, unit="OtherPackage")

    def test_invalid_graphs(self):
        source = manuscript("positiveImage")
        data = encode(export(source))

        def corrupt(path, value):
            graph = json.loads(data)
            node = graph
            for step in path[:-1]:
                node = node[step]
            node[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                validate(graph, source)

        for field, value in [
            ("verified", True), ("verified", 0), ("edgeVersion", True), ("version", 1),
            ("revision", "0" * 64), ("edges", []), ("syntax", []), ("format", "lean"),
        ]:
            corrupt([field], value)
        corrupt(["tokens", 1, "span", 0], 0)
        corrupt(["tokens", 0, "text"], "lemma")
        corrupt(["syntax", 0, "span", 1], 0)
        corrupt(["edges", 0, "to"], "missing")
        corrupt(["edges", 0, "role"], "operand")
        rows = json.loads(data)["nodes"]
        corrupt(["nodes", 1, "id"], rows[0]["id"])
        sig = next(i for i, n in enumerate(rows) if n["kind"] == "structure")
        corrupt(["nodes", sig, "signature"], ["∈", "ℕ", "Set ℝ", "Prop"])
        with self.assertRaises(ValueError):
            validate(json.loads(data), source.replace("A ⊆ B", "B ⊆ A"))

    def test_paper_and_proof(self):
        graph = self.check_graph(manuscript("paper"))
        self.assertEqual([n["form"] for n in select(graph, "paper")],
                         ["title", "author", "abstract", "section", "subsection", "prose",
                          "equation", "reference", "reference"])
        result, display = select(graph, "paper", form="reference")
        self.assertEqual(targets(graph, result, "target"), select(graph, "declaration"))
        equation, = targets(graph, display, "target")
        formula, = targets(graph, equation, "formula")
        self.assertEqual((formula["op"], formula["type"]), ("∀", "Prop"))
        missing = self.check_graph(manuscript("paper", True))
        self.assertTrue(select(missing, "paper", value="missing", status="unknown"))
        open_graph = self.check_graph(manuscript("dependency", True))
        self.assertEqual([r["value"] for r in select(open_graph, "reason", status="open")], ["?missing"])
        chain = self.check_graph((ROOT / "examples/strict_bound.lath").read_text())
        weak, strict = select(chain, "step", form="comparison")
        self.assertEqual((weak["op"], strict["op"]), ("≤", "<"))
        self.assertEqual(targets(chain, weak, "right"), targets(chain, strict, "left"))

    def test_public_manuscripts(self):
        seen = set()
        for name, source in examples():
            with self.subTest(name=name):
                self.assertNotIn(name, seen)
                seen.add(name)
                graph = self.check_graph(source, unit=name)
                self.assertFalse(graph["errors"])
                self.assertTrue(select(graph, "declaration"))
                if not name.endswith(":True"):
                    for expr in select(graph, "expression"):
                        self.assertEqual(expr["status"], "resolved", expr)
        self.assertEqual(len(seen), 15 + 12 * 2 + 42 * 2)
        fresh = subprocess.check_output(
            [sys.executable, "-c", "from tests.qualification_mir import corpus_hash; print(corpus_hash())"],
            cwd=ROOT, env={**os.environ, "PYTHONHASHSEED": "12289"}, text=True, timeout=60,
        ).strip()
        self.assertEqual(fresh, corpus_hash())

    def test_typed_expressions(self):
        graph = self.check_graph(manuscript("throughComposition"))
        self.assertEqual([n["type"] for n in select(graph, "declaration")],
                         ["ℕ → ℝ", "ℝ → ℝ", "ℝ → Prop", "Set ℝ", "Proof"])
        for op, expected in [
            ("∘", ["∘", "ℝ → ℝ", "ℕ → ℝ", "ℕ → ℝ"]), ("↑", ["↑", "ℕ", "ℝ"]),
            ("∈", ["∈", "ℝ", "Set ℝ", "Prop"]),
        ]:
            expr, = select(graph, "expression", op=op)
            structure, = targets(graph, expr, "structure")
            self.assertEqual(structure["signature"], expected)
        wrong = self.check_graph(manuscript("throughComposition", True))
        self.assertTrue(select(wrong, "expression", op="∘", status="invalid"))
        for formula, state in [
            ("0 < 1", "ambiguous"), ("(0 : ℕ) < 1", "resolved"),
            ("(↑(1 : ℝ) : ℝ) < 2", "invalid"), ("x < 2", "unknown"),
        ]:
            case = self.check_graph(formula, "formula")
            root = select(case, "expression")[-1]
            self.assertEqual(root["status"], state)
            if state != "resolved":
                self.assertIsNone(root["type"])
                self.assertEqual(targets(case, root, "structure"), [])
