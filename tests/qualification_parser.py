"""R01. Differential checks and seeded recovery probes for the Rust parser."""

import hashlib
import json
import random
import subprocess
import unittest

from tests.qualification_mir import ROOT, examples
from tools.specification import CONTROL, GRAMMAR, PAIRS, parse, tokens

BINARY = ROOT / "target/release/lath-preview"
SEED = 0x4C415448


def reference_tree(root):
    """Encode the specification tree in depth-first postorder."""
    result = []

    def visit(node):
        children = [visit(child) for child in node.children]
        result.append(dict(kind=node.kind, span=[node.start, node.end], children=children))
        return len(result) - 1

    visit(root)
    return result


def malformed():
    """Ten families with 1,000 distinct inputs each. None needs proof checking."""
    rng = random.Random(SEED)
    for i in range(1_000):
        name = f"v{i}_{rng.randrange(100_000)}"
        domain = rng.choice(("ℝ", "ℕ"))
        nl = rng.choice(("\n", "\r\n"))
        term = rng.choice(("x", "(x + 2)", "f(x)", "y × z", "(g ∘ f)(x)"))
        op = rng.choice(("+", "×", "·", "*", "^", "∪", "∩"))
        noise = "".join(rng.choices('x01()<>≤ ∀ℝ↓?+⌘\t"\\🙂', k=rng.randrange(1, 45)))
        yield f"define {name}(x : {domain}) = {term} {op}"
        yield f"theorem {name}{nl}show ∀ x : {domain} x = x{nl}proof{nl}by reflexivity{nl}end"
        yield f"lemma {name}{nl}show {term} < y < z{nl}proof{nl}by h{nl}end"
        yield f"define {name} : Set {domain} = {{x 0 ≤ {term}}}"
        yield f"conjecture {name}{nl}show ∃ x : {domain}, x = {term}"
        yield f"module {name}{nl}import A{nl}module B{nl}define a : {domain} = 0"
        yield f"theorem {name}{nl}show P{nl}proof{nl}cases h{nl}case left a{nl}by a{nl}end"
        yield f'title "{name}\\q{noise}"'
        yield f"define {name} : {domain} = {'(' * rng.randrange(1, 10)}{term}"
        yield f"-- {name}{nl}@{noise}{nl}define b : {domain} = 2"


class ParserTests(unittest.TestCase):
    def batch(self, requests):
        payload = [dict(production=kind, source=source) for kind, source in requests]
        proc = subprocess.run(
            [BINARY, "syntax-batch"], input=json.dumps(payload, ensure_ascii=False).encode(),
            capture_output=True, cwd=ROOT, timeout=60,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stderr, b"")
        results = json.loads(proc.stdout)
        self.assertIsInstance(results, list)
        self.assertEqual(len(results), len(requests))
        return results

    def check_report(self, report, source, production="document", *, complete=True):
        self.assertIs(type(report["version"]), int)
        self.assertEqual(report["version"], 1)
        self.assertIs(report["complete"], complete)
        self.assertIs(report["verified"], False)
        data = source.encode()
        end = 0
        for token in report["tokens"]:
            self.assertEqual(token["start"], end)
            self.assertLess(end, token["end"])
            self.assertLessEqual(token["end"], len(data))
            self.assertEqual(data[end:token["end"]], token["text"].encode())
            end = token["end"]
        self.assertEqual(end, len(data))
        syntax = report["syntax"]
        self.assertTrue(syntax)
        self.assertTrue(report["ast"])
        for tree in (syntax, report["ast"]):
            consumed = set()
            for index, node in enumerate(tree):
                self.assertTrue(node["kind"])
                self.assertIsInstance(node["children"], list)
                if tree is syntax:
                    start, stop = node["span"]
                    self.assertTrue(0 <= start <= stop <= len(data))
                    data[start:stop].decode()
                else:
                    self.assertIs(type(node["origin"]), int)
                    self.assertIn(node["origin"], range(len(syntax)))
                for child in node["children"]:
                    self.assertIs(type(child), int)
                    self.assertIn(child, range(index))
                    self.assertNotIn(child, consumed)
                    consumed.add(child)
                    if tree is syntax:
                        a, b = syntax[child]["span"]
                        self.assertTrue(start <= a <= b <= stop)
                        start = b
            self.assertEqual(consumed, set(range(len(tree) - 1)))
        if not complete:
            self.assertTrue(report["diagnostics"])
            for diagnostic in report["diagnostics"]:
                self.assertEqual(diagnostic["code"], "syntax.invalid")
                start, stop = diagnostic["span"]
                self.assertTrue(0 <= start <= stop <= len(data))
                data[start:stop].decode()
            if production != "document":
                self.assertEqual(syntax[-1]["kind"], "invalid")
            return
        self.assertEqual(report["diagnostics"], [])
        self.assertEqual(syntax, reference_tree(parse(source, production)))
        kinds = {"NL": "newline", "NAME": "name", "TEXT": "text", "NUM": "number",
                 "HOLE": "hole", "literal": "symbol"}
        expected = [
            dict(kind="name" if t.text in CONTROL else kinds.get(t.kind, t.kind),
                 start=t.start, end=t.end, text=t.text)
            for t in tokens(source)
        ]
        self.assertEqual(report["tokens"], expected)

    def test_productions(self):
        self.assertEqual(PAIRS.keys(), GRAMMAR.keys())
        self.assertEqual(len(PAIRS), 86 + 5 + 29 + 22 + 3 + 3)  # Families and directed substitutions.
        self.assertTrue(all(good != bad for good, bad in PAIRS.values()))
        batch = [(kind, source) for kind, pair in PAIRS.items() for source in pair]
        for (kind, source), report in zip(batch, self.batch(batch), strict=True):
            with self.subTest(production=kind, source=source):
                self.check_report(report, source, kind, complete=source == PAIRS[kind][0])

    def test_documents(self):
        corpus = list(examples())
        self.assertEqual(len(corpus), 15 + 12 * 2 + 42 * 2)
        corpus.append(("trivia", '-- αβ\r\n \t\r\ntitle "A -- B 🧮"\r\n\tdefine f(x : ℝ) = x -- ✧'))
        batch = [("document", source) for _, source in corpus]
        for (name, source), report in zip(corpus, self.batch(batch), strict=True):
            with self.subTest(name=name):
                # Semantic mutants must remain syntactically valid.
                self.check_report(report, source)
                if name.startswith("method:"):
                    methods = [n["value"] for n in report["ast"] if n["kind"] == "method"]
                    self.assertEqual(methods, [name.split(":")[1]])

    def test_malformed(self):
        sources = list(malformed())
        self.assertEqual(len(sources), 10_000)
        self.assertEqual(len(set(sources)), 10_000)
        digest = hashlib.sha256()
        for source in sources:
            data = source.encode()
            digest.update(len(data).to_bytes(8, "big"))
            digest.update(data)
        self.assertEqual(digest.hexdigest(),
                         "6e4ee6e4450b8577ebcefc8771c7cbb00e8f4e03bdb992f8a9b3125f50bc912f")
        for offset in range(0, len(sources), 128):
            batch = [("document", src) for src in sources[offset:offset + 128]]
            with self.subTest(seed=SEED, batch_start=offset):
                results = self.batch(batch)
                for i, ((_, src), result) in enumerate(zip(batch, results, strict=True)):
                    with self.subTest(index=offset + i, source=src):
                        with self.assertRaises(ValueError):
                            parse(src)
                        self.check_report(result, src, complete=False)

    def test_recovery(self):
        left = "define a : ℕ = 1\r\n"
        right = "define b : ℕ = 2"
        broken = ["define c : ℕ = +", "title \"unclosed", "@ bad 🧮", "-- α\u2028hidden"]
        batch = [("document", left + line + "\r\n" + right) for line in broken]
        results = self.batch(batch)
        self.assertEqual(results, self.batch(batch))
        for (_, src), report in zip(batch, results, strict=True):
            with self.subTest(source=src):
                self.check_report(report, src, complete=False)
                tree = report["syntax"]
                self.assertEqual(tree[-1]["kind"], "document")
                items = [tree[i] for i in tree[-1]["children"]]
                self.assertEqual([n["kind"] for n in items], ["item", "invalid", "item"])
                self.assertEqual(items[0]["span"], [0, len(left.encode())])
                end = len(src.encode())
                self.assertEqual(items[-1]["span"], [end - len(right.encode()), end])
                ast = report["ast"]
                children = [ast[i] for i in ast[-1]["children"]]
                self.assertEqual([n["kind"] for n in children], ["declaration", "invalid", "declaration"])
                self.assertEqual([n["value"] for n in ast if n["kind"] == "name"], ["a", "b"])
                self.assertEqual(report["diagnostics"][0]["span"], items[1]["span"])
        deep = [
            ("term", "(" * 1_024 + "x"), ("formula", "¬" * 2_048),
            ("document", ""), ("document", "-- comment only\r\n"),
        ]
        for (kind, src), report in zip(deep, self.batch(deep), strict=True):
            self.check_report(report, src, kind, complete=False)

    def test_expressions(self):
        # Hand-written expected operands protect grouping and operator direction
        # even if both readers happen to share a grammar defect.
        cases = [
            ("finish", "by automatic", ("by", ("application", "automatic"))),
            ("finish", "by automatic reasoning", ("by", ("automatic",))),
            ("finish", "by auto", ("by", ("automatic",))),
            ("finish", "by Lean symmetry", ("by", ("explicit", ("application", "symmetry")))),
            ("finish", "by symmetry", ("by", ("method", "symmetry"))),
            ("finish", "by ?hole", ("by", ("hole", "hole"))),
            ("finish", "by admit", ("by", ("admission", "admit"))),
            ("finish", "by sorry", ("by", ("admission", "sorry"))),
            ("finish", "by implication h p", ("by", ("logic", ("binary", "implication"), "h", "p"))),
            ("finish", "by Lean Eq.trans h (Eq.symm k)",
             ("by", ("explicit", ("application", "Eq.trans", "h", ("application", "Eq.symm", "k"))))),
            ("term", "a + b + c", ("+", ("+", "a", "b"), "c")),
            ("term", "a + b · c ^ 2", ("+", "a", ("*", "b", ("^ 2", "c")))),
            ("term", "f (x + 01)", ("apply", "f", ("+", "x", ("number", "01")))),
            ("term", "(g ∘ h ∘ f)(x)", ("apply", ("∘", "g", ("∘", "h", "f")), "x")),
            ("term", "(↑n : ℝ)", ("↑", "n")),
            ("term", "(↑n : ℤ)", ("↑ℤ", "n")),
            ("term", "-z ^ 2", ("neg", ("^ 2", "z"))),
            ("term", "(-z) ^ 2", ("^ 2", ("neg", "z"))),
            ("term", "x - -y - z", ("-", ("-", "x", ("neg", "y")), "z")),
            ("term", "(↑(1 : ℕ) : ℝ)", ("↑", ("annotate", ("number", "1"), ("domain", "ℕ")))),
            ("formula", "P → Q → R", ("→", "P", ("→", "Q", "R"))),
            ("formula", "x ∈ A ∪ B ∩ C", ("∈", "x", ("∪", "A", ("∩", "B", "C")))),
            ("formula", "A.x <= y × z", ("≤", "A.x", ("*", "y", "z"))),
            ("formula", "¬P(x) ∧ Q ∨ R", ("∨", ("∧", ("¬", ("apply", "P", "x")), "Q"), "R")),
            ("formula", "∀ x : ℝ, x ∈ A → P(x)",
             ("∀", ("name", "x"), ("domain", "ℝ"), ("→", ("∈", "x", "A"), ("apply", "P", "x")))),
        ]
        results = self.batch([(kind, src) for kind, src, _ in cases])
        for (kind, src, expected), report in zip(cases, results, strict=True):
            with self.subTest(source=src):
                self.check_report(report, src, kind)
                shapes = []
                for node in report["ast"]:
                    children = [shapes[i] for i in node["children"]]
                    if node["kind"] == "reference":
                        self.assertEqual(children, [])
                        shapes.append(node["value"])
                    elif "value" in node:
                        shapes.append((node["kind"], node["value"], *children))
                    else:
                        shapes.append((node["kind"], *children))
                self.assertEqual(shapes[-1], expected)
