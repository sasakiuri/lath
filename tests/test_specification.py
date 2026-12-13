"""Public v1 grammar and judgment fixtures. No kernel verdicts are inferred."""

from pathlib import Path
import tomllib
import unittest

from tests.spec_catalog import CatalogTests
from tools.spec_catalog import METHODS, method_source
from tools.specification import DIRECTORY, GRAMMAR, PAIRS, SPEC, parse, tokens

__all__ = ["CatalogTests", "SpecificationTests"]
ROOT = Path(__file__).resolve().parents[1]
CASES = tomllib.loads((DIRECTORY / "judgments.toml").read_text())["case"]


def descendants(node, kind):
    if node.kind == kind:
        yield node
    for child in node.children:
        yield from descendants(child, kind)


def captures(node, scope=frozenset()):
    """Check the fresh-name side condition in quantified statement fixtures."""
    if node.kind == "statement":
        scope = frozenset(
            name.text
            for binding in descendants(node, "binding")
            for name in descendants(binding, "NAME")
        )
    if node.kind == "quantified":
        name = node.children[1].text
        if name in scope:
            yield name
        scope = scope | {name}
    for child in node.children:
        yield from captures(child, scope)


class SpecificationTests(unittest.TestCase):
    def test_complete_grammar(self):
        self.assertEqual(SPEC["version"], 1)
        self.assertEqual(set(PAIRS), set(GRAMMAR))
        terminals = {"NAME", "TEXT", "NUM", "HOLE", "NL", "METHOD"}
        reachable = set()
        pending = ["document"]
        while pending:
            name = pending.pop()
            if name in reachable or name in terminals:
                continue
            reachable.add(name)
            for alternative in GRAMMAR[name]:
                self.assertTrue(alternative)
                for part in alternative:
                    if not part.startswith('"'):
                        pending.append(part.rstrip("?*+"))
        self.assertEqual(reachable, set(GRAMMAR))

    def test_every_production_accepts_and_rejects(self):
        for name, (good, bad) in PAIRS.items():
            with self.subTest(name=name):
                self.assertEqual(parse(good, name).kind, name)
                self.assertTrue(bad)
                # Even the rejection must tokenize, exercising the named grammar.
                self.assertTrue(list(tokens(bad)))
                with self.assertRaises(ValueError):
                    parse(bad, name)
        with self.assertRaises(ValueError):
            parse("x", "unknown")

    def test_lexical_rules(self):
        for good, bad in [
            ('title "A -- B"', 'title "unfinished'),
            ("by ?missing", "by ?1"),
            ("by ?a2_b", "by ? a"),
            ("by Lean Eq.symm h", "by Lean admit"),
            ("by Lean x", "by Lean (by x)"),
            ("by admit", "by admit h"),
            ("by sorry", "by sorry h"),
            ("take x", "take show"),
            ("take x", "take x\r"),
            ("take x", "take x!"),
        ]:
            production = "heading" if good.startswith("title") else (
                "action" if good.startswith("take") else "finish"
            )
            with self.subTest(good=good):
                parse(good, production)
                with self.assertRaises(ValueError):
                    parse(bad, production)

    def test_existing_manuscripts_and_method_priority(self):
        for directory in ("examples", "benchmarks/fixtures/explicit"):
            paths = sorted((ROOT / directory).rglob("*.lath"))
            self.assertTrue(paths)
            for path in paths:
                with self.subTest(source=path):
                    parse(path.read_bytes().decode())
        for phrase in METHODS:
            for reject in (True, False):
                with self.subTest(phrase=phrase, reject=reject):
                    doc = parse(method_source(phrase, reject=reject))
                    method, = descendants(doc, "METHOD")
                    self.assertEqual(" ".join(t.text for t in method.children), phrase)
        self.assertFalse(list(descendants(parse("Lean symmetry", "reason"), "METHOD")))

    def test_precedence_and_binder_extent(self):
        formula = parse("∀ x : ℝ, ¬P(x) ∧ Q ∨ R → S → T", "formula")
        quantified, = descendants(formula, "quantified")
        self.assertEqual(quantified.end, formula.end)
        self.assertEqual(len(list(descendants(quantified, "implication"))), 3)
        outer, inner = descendants(quantified, "consequent")
        self.assertLess(outer.start, inner.start)
        self.assertEqual(outer.end, inner.end)
        first = next(descendants(quantified, "conjunction"))
        self.assertEqual(first.end, len("∀ x : ℝ, ¬P(x) ∧ Q".encode()))
        arithmetic = parse("x + y * z ^ 2", "term")
        factor, = descendants(arithmetic, "factor")
        self.assertEqual((factor.start, factor.end), (6, 13))
        square, = descendants(factor, "square")
        self.assertEqual((square.start, square.end), (10, 13))

    def test_judgment_mutations_are_grammatical(self):
        # Semantic mutants are inputs for the later scope, typing and audit
        # suites. A parser rejection would make those controls ineffective.
        names = {case["name"] for case in CASES}
        self.assertEqual(len(names), len(CASES))
        self.assertTrue({"capture", "prematureWitness", "branchLeak", "dependency"} <= names)
        for case in CASES:
            source, old = case["source"], case["original"]
            with self.subTest(case=case["name"]):
                self.assertEqual(source.count(old), 1)
                self.assertTrue(case["reject"])
                self.assertEqual(list(captures(parse(source))), [])
                mutant = source.replace(old, case["mutation"])
                self.assertNotEqual(source, mutant)
                changed = parse(mutant)
                if case["name"] == "capture":
                    self.assertEqual(list(captures(changed)), ["x"])

    def test_byte_offsets_and_trivia(self):
        source = '-- ∀\r\n \r\ntitle "A -- B"\r\n\tdefine f(x : ℝ) = x -- ✧'
        data = source.encode()
        offset = 0
        for token in tokens(source):
            self.assertEqual(token.start, offset)
            self.assertEqual(token.text.encode(), data[offset:token.end])
            offset = token.end
        self.assertEqual(offset, len(data))
        tree = parse(source)
        text, = descendants(tree, "TEXT")
        self.assertEqual(data[text.start:text.end], b'"A -- B"')
        definition, = descendants(tree, "definition")
        self.assertEqual(data[definition.start:definition.end].decode(), "define f(x : ℝ) = x -- ✧")
