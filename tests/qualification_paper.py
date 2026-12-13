"""D01 public manuscript pairs and negative linking controls."""

import copy
from dataclasses import replace
from hashlib import sha256
import json
import tomllib
import unittest

from tools.spec_mir import encode, export
from tools.spec_paper import Bibliography, PaperError, build, validate
from tools.specification import DIRECTORY


CASES = {r["name"]: r for r in tomllib.loads((DIRECTORY / "judgments.toml").read_text())["case"]}
PAPER = CASES["paper"]["source"]
DISPLAY = "equation identity : ∀ n : ℕ, n = n\n"
BIB = "bibliography sources\n"
CITATION = "cite Order\n"


def library(*records):
    payload = json.dumps([1, "sources", records], separators=(",", ":"), ensure_ascii=False)
    return Bibliography("sources", records, sha256(payload.encode()).hexdigest())


BOOKS = library(("Logic", "A. Author, Propositions"), ("Order", "B. Author, Relations ≤"))


def flatten(items):
    for item in items:
        yield item["id"]
        yield from flatten(item.get("children", []))


def formal(graph):
    """Every anchored mathematical record and its edges, excluding surrounding prose."""
    rows = [n for n in graph["nodes"] if n["kind"] != "paper" or n["form"] == "equation"]
    keys = {row["id"] for row in rows}
    return rows, [edge for edge in graph["edges"] if edge["from"] in keys]


class PaperTests(unittest.TestCase):
    def reject(self, source, code, *, bibliography=None):
        with self.assertRaises(PaperError) as failure:
            build(source, unit="Example.Order", bibliography=bibliography)
        error = failure.exception
        self.assertEqual((error.code, error.unit), (code, "Example.Order"))
        self.assertEqual(error.revision, sha256(source.encode()).hexdigest())
        start, end = error.span
        self.assertTrue(0 <= start < end <= len(source.encode()))
        return source.encode()[start:end].decode()

    def test_bibliography(self):
        source = CITATION + BIB + "cite Logic\n"
        tree = build(source, bibliography=BOOKS)
        before, book, after = tree["items"]
        self.assertEqual(tree["bibliography"], {"id": book["id"], "sha256": BOOKS.sha256})
        self.assertEqual(tree["citations"], [dict(before, entry=1), dict(after, entry=0)])
        for text, resource, code in (
            (source, None, "unresolved"),
            (source, replace(BOOKS, name="other"), "unresolved"),
            (CITATION, BOOKS, "unresolved"),
            (source.replace("Order", "order"), BOOKS, "unresolved"),
            (source, replace(BOOKS, entries=BOOKS.entries[::-1]), "stale"),
            (source, replace(BOOKS, sha256="0" * 64), "stale"),
            (BIB, library(), "bibliography"),
            (BIB, library(("Order", "")), "bibliography"),
            (BIB, library(("Bad.Key", "title")), "bibliography"),
            (BIB, library(("Order",)), "bibliography"),
        ):
            with self.subTest(code=code, source=text):
                self.reject(text, "document." + code, bibliography=resource)

    def test_displays(self):
        form = "equation bound : ∀ k : ℕ, k < next k\n"
        definition = "define next(n : ℕ) : ℕ = n + 1\n"
        tree = build(definition + form)
        graph = tree["mir"]
        nodes = {n["id"]: n for n in graph["nodes"]}
        display = tree["items"][1]["id"]
        root, = [e["to"] for e in graph["edges"] if e["from"] == display and e["role"] == "formula"]
        self.assertEqual((nodes[root]["type"], nodes[root]["op"]), ("Prop", "∀"))
        reference, = [n for n in nodes.values() if n.get("value") == "next"]
        self.assertEqual(reference["ref"], tree["items"][0]["id"])
        self.reject(form + definition, "document.formula")
        for expression in ("x < 1", "0 < 1", "(0 : ℕ) < (0 : ℝ)", "∀ k : ℕ, ∀ k : ℕ, k = k"):
            with self.subTest(expression=expression):
                self.reject(f"equation e : {expression}", "document.formula")
        self.reject("equation e : 0 +", "syntax.invalid")
        # A declared signature alone cannot resolve a display's dependencies.
        for body in ("x", "(0 : ℝ)"):
            prefix = f"define p : ℕ = {body}\n"
            self.reject(prefix + "equation test : p = p", "document.formula")
            self.reject(prefix + "define q : ℕ = p\nequation test : q = q", "document.formula")
            self.assertFalse(build(prefix + DISPLAY)["verified"])

    def test_duplicate_targets(self):
        definition = "define identity(n : ℕ) : ℕ = n\n"
        for source in (
            definition * 2, DISPLAY * 2, definition + DISPLAY,
            "reference identity\n" + DISPLAY * 2, PAPER + "reference identity\n",
            CITATION * 2 + BIB, BIB * 2,
        ):
            with self.subTest(source=source):
                self.reject(source, "document.duplicate", bibliography=BOOKS)
        self.reject(BIB, "document.duplicate", bibliography=library(("k", "A"), ("k", "B")))

    def test_formal_identity(self):
        for name, row in CASES.items():
            with self.subTest(name=name):
                source = row["source"]
                original = export(source)
                changed = source.replace("theorem ", "theorem  ").replace("\n", "  \r\n")
                prefix = '-- ∀ π\r\nprose "A revision -- with Unicode 🎓"\r\n'
                if name == "paper":
                    changed = changed.replace("title ", prefix + "title ")
                else:
                    changed = prefix + changed
                revised = build(changed + 'section "Notes"\nprose "Details"\n')
                self.assertNotEqual(original["revision"], revised["mir"]["revision"])
                self.assertEqual(formal(original), formal(revised["mir"]))
                self.assertEqual(
                    list(flatten(revised["items"])),
                    [n["id"] for n in revised["mir"]["nodes"] if n["kind"] in ("declaration", "paper")],
                )
                self.assertEqual("".join(t["text"] for t in revised["mir"]["tokens"]),
                                 changed + 'section "Notes"\nprose "Details"\n')
        self.assertEqual(len(CASES), 12)

    def test_headings(self):
        source = (
            'title "≤ and --"\nauthor "One"\nauthor "Two"\nabstract "Summary"\n'
            'section "A"\nprose "One"\nsubsection "A1"\nprose "Two"\n'
            'subsection "A2"\nsection "B"\nprose "Three"'
        )
        tree = build(source)
        items = tree["items"]
        rows = {n["id"]: n for n in tree["mir"]["nodes"]}

        def words(group):
            return [rows[item["id"]]["value"] for item in group]

        self.assertEqual(words(items), ["≤ and --", "One", "Two", "Summary", "A", "B"])
        self.assertEqual(words(items[4]["children"]), ["One", "A1", "A2"])
        self.assertEqual(words(items[4]["children"][1]["children"]), ["Two"])
        self.assertEqual(words(items[5]["children"]), ["Three"])
        self.reject('subsection "No parent"', "document.subsection")
        for form in ("title", "author", "abstract"):
            line = f'{form} "Bad metadata"\n'
            self.reject(source + "\n" + line, "document.metadata")
            if form != "author":
                self.reject(line * 2, "document.duplicate")

    def test_links(self):
        reordered = PAPER.replace("reference identity\n", "").replace(
            'section "Order"', 'reference identity\nsection "Order"'
        )
        graph = build(reordered)["mir"]
        by_id = {n["id"]: n for n in graph["nodes"]}
        links = {by_id[e["from"]]["value"]: by_id[e["to"]] for e in graph["edges"]
                 if e["role"] == "target" and by_id[e["from"]]["kind"] == "paper"}
        self.assertEqual(links["selfBound"]["form"], "theorem")
        self.assertEqual(links["identity"]["form"], "equation")
        self.assertEqual(set(links), {"identity", "selfBound"})
        bad = CASES["paper"]
        source = PAPER.replace(bad["original"], bad["mutation"])
        self.assertEqual(self.reject(source, "document.unresolved").strip(), "reference missing")
        for target in ("n", "Order", "Elsewhere.selfBound", "SelfBound"):
            with self.subTest(target=target):
                self.reject(PAPER + f"reference {target}\n", "document.unresolved")

    def test_snapshot(self):
        source = PAPER + CITATION + BIB
        tree = build(source, unit="A", bibliography=BOOKS)
        data = encode(tree)
        self.assertEqual(data, encode(build(source, unit="A", bibliography=BOOKS)))
        validate(json.loads(data), source, unit="A", bibliography=BOOKS)
        for path, value in (
            (["version"], True), (["verified"], True), (["mir", "verified"], True),
            (["items", 0, "id"], "missing"), (["citations", 0, "entry"], 0),
            (["bibliography", "sha256"], "f" * 64),
        ):
            altered = copy.deepcopy(tree)
            pointer = altered
            for field in path[:-1]:
                pointer = pointer[field]
            pointer[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                validate(altered, source, unit="A", bibliography=BOOKS)
        for changed, unit in ((source + "-- new", "A"), (source.replace("n = n", "n < n"), "A"),
                              (source, "B")):
            with self.assertRaises(ValueError):
                validate(tree, changed, unit=unit, bibliography=BOOKS)

    def test_unverified(self):
        prefix = (
            'prose "verified theorem proof end"\n'
            'axiom premise\n  show ⊥\nend\nconjecture question\n  show ⊥\nend\n'
        )
        source = prefix + PAPER[PAPER.index("public theorem"):]
        for reason in ("reflexivity", "?gap", "sorry", "admit"):
            with self.subTest(reason=reason):
                tree = build(source.replace("reflexivity", reason))
                self.assertIs(tree["verified"], False)
                self.assertIs(tree["mir"]["verified"], False)
                rows = tree["mir"]["nodes"]
                self.assertEqual([(n["form"], n["status"]) for n in rows if n["kind"] == "declaration"],
                                 [(f, "unchecked") for f in ("axiom", "conjecture", "theorem")])
                result, = [n for n in rows if n["kind"] == "reason"]
                self.assertEqual(result["status"], "unchecked" if reason == "reflexivity" else "open")
