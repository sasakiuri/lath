"""Select a pinned application, recover it, and inspect the checked terms."""

import json
import unittest

from tests.formal_audit import encode
from tests.formal_functions import inspect, mathlib_environment
from tests.formal_lookup import EXAMPLES, NAMES, PIN, SOURCE, lookup, query
from tests.formal_operations import applied
from tests.formal_proofs import summarize
from tests.formal_scalars import PREVIEW, command
from tests.qualification_al02 import signature


CLAIMS = ["Examples.contrapositive", "Examples.member", "Examples.exchange", "Examples.inverseUnique"]
TARGETS = {name: "theorem" for name in CLAIMS}
THEOREMS = [NAMES[i] for i in (0, 1, 3, 2)]
ARITIES = [4, 6, 5, 7]


def select(source, report):
    return {
        "query": {"mathlib": PIN, "source": source, "budget": report["budget"]},
        "revision": report["mir"]["revision"],
        "choices": [g["candidates"][0]["offer"]["id"] for g in report["goals"]],
    }


def cite(payload, expected=0):
    return json.loads(command([PREVIEW, "library-cite"], expected=expected, payload=encode(payload)))


def compile_source(source):
    result = json.loads(command([PREVIEW, "library-proof"], payload=source.encode()))
    if result["state"] != "pending" or result["verified"]:
        raise ValueError("Unexpected verification claim")
    return result


def binders(mir):
    return [(n["id"], n["name"], n["role"]) for n in mir["nodes"]
            if n["kind"] == "binder" and n["role"] != "universe"]


def references(mir):
    """References in the citation terms after lowering, independent of alias names."""
    nodes = {n["id"]: n for n in mir["nodes"]}
    steps = tuple(n["origin"] + "/" for n in nodes.values() if n["kind"] == "step")
    return [e["to"] for e in mir["edges"] if e["role"] == "refers"
            and nodes[e["from"]]["origin"].startswith(steps) and nodes[e["to"]]["kind"] == "binder"]


def call(row, count):
    graph = row["bodyExpr"].copy()
    for _ in range(count):
        node = graph["nodes"][graph["root"]]
        if node["kind"] != "lambda":
            raise ValueError("Missing binder")
        graph["root"] = node["body"]
    return applied(graph, 0, "lambda")[1]


class Citations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = mathlib_environment()
        cls.search = lookup()

    def test_applications(self):
        request = select(SOURCE, self.search)
        request["choices"].reverse()
        selected = cite(request)
        self.assertEqual((selected["format"], selected["version"]), ("lath.library-cite", 1))
        self.assertFalse(selected["verified"])
        self.assertEqual(selected["baseRevision"], request["revision"])
        self.assertEqual(selected["environment"], self.search["environment"])
        self.assertEqual([a["application"] for a in selected["applied"]], selected["replayed"])
        self.assertEqual([r["citation"] for r in selected["replayed"]], THEOREMS)
        self.assertEqual([r["locals"] for r in selected["replayed"]], [list(range(k)) for k in ARITIES])
        explicit = []
        for goal, first in zip(self.search["goals"], [2, 4, 2, 5], strict=True):
            explicit.extend(c["binder"] for c in goal["context"][first:])
        lean = (EXAMPLES / "Citations.lean").read_text(encoding="utf-8")
        expected = inspect(lean, TARGETS, (), environment=self.env)
        for text in (selected["source"], selected["recovered"]):
            other = compile_source(text)
            self.assertEqual(binders(other["mir"]), binders(self.search["mir"]))
            self.assertEqual(references(other["mir"]), explicit)
            code = other["emission"]["code"]
            self.assertEqual(code, selected["emission"]["code"])
            rows = inspect(code, TARGETS, (), environment=self.env)
            for claim, const, count in zip(CLAIMS, THEOREMS, ARITIES, strict=True):
                row = rows[claim]
                self.assertEqual(summarize(row), summarize(expected[claim]))
                self.assertEqual(row["levelParams"], [] if count == 4 else ["u"])
                self.assertEqual(row["axioms"], [])
                if count in (5, 7):
                    self.assertEqual(signature(row), count)
                self.assertEqual(call(row, count), [const, *reversed(range(count))])
                print(" ", claim, call(row, count), "checked Core arguments")

    def test_duplicate_premise(self):
        source = SOURCE.split("theorem member")[0].replace(
            "assume ab : A → B", "assume mt : A → B\n  assume ab : A → B")
        source = ("-- 𝔸 ?logic\n" + source.replace("by ?logic", "by ?logic -- 𝔹")).replace("\n", "\r\n")
        search = lookup(source)
        [goal] = search["goals"]
        [candidate] = goal["candidates"]
        offer = candidate["offer"]
        self.assertNotEqual(offer["alias"], "mt")
        self.assertIn(candidate["arguments"][2]["value"], ("mt", "ab"))
        self.assertEqual(len(set(offer["binders"][-2:])), 2)
        selected = cite(select(source, search))
        raw = selected["source"]
        inserted = f'use Function.mt as {offer["alias"]}\r\n'
        self.assertEqual(raw.replace(inserted, "", 1), source.replace("by ?logic", "by " + offer["reason"]))
        for text in (raw, selected["recovered"]):
            mir = compile_source(text)["mir"]
            self.assertEqual(references(mir), offer["binders"][-2:])
            self.assertEqual(binders(mir), binders(search["mir"]))
        print("  equal types, distinct identities", offer["binders"], selected["replayed"])

    def test_missing_or_wrong_instance(self):
        changed = SOURCE.replace("  assume hz : x * z = 1\n", "")
        changed = changed.replace("commutative semigroup p on A",
                                  "commutative semigroup p on A\n"
                                  "  commutative semigroup q on A\n  use operation p")
        changed = changed.replace("a * (b * c) = b * (a * c)",
                                  "q.operation(a, q.operation(b, c)) = q.operation(b, q.operation(a, c))")
        report = lookup(changed)
        exchange, unique = report["goals"][-2:]
        self.assertFalse(exchange["candidates"])
        [partial] = unique["candidates"]
        self.assertEqual(partial["remaining"], [6])
        self.assertFalse(partial["metaChecked"])
        self.assertNotIn("offer", partial)
        request = select(SOURCE, self.search)
        request["query"]["source"] = changed
        request["revision"] = report["mir"]["revision"]
        self.assertIn("library.selection", cite(request, 2)["error"]["message"])
        print("  inactive q excluded, open premise", partial["arguments"][-1]["type"])

    def test_stale_or_invented_selection(self):
        request = select(SOURCE, self.search)
        first, *others = request["choices"]
        for update, message in [
            ({"revision": "0" * 64}, "library.revision"),
            ({"choices": [first, first, *others[1:]]}, "library.selection"),
            ({"choices": ["0" * 64, *others]}, "library.selection"),
            ({"choices": [first]}, "library.selection"),
            ({"proof": "by other"}, "unknown field"),
        ]:
            reply = cite({**request, **update}, 2)
            self.assertIn(message, reply["error"]["message"])
            self.assertNotIn("source", reply)
            self.assertNotIn("emission", reply)
            print("  refused", reply["error"]["message"])
        unsupported = SOURCE.replace("use Set as Sets", "use congr_arg_heq as dependent\nuse Set as Sets")
        reply = query(unsupported, expected=2)
        [issue] = reply["diagnostics"]
        self.assertEqual(issue["code"], "library.dependentResult")
        self.assertEqual(unsupported.encode()[slice(*issue["span"])], b"congr_arg_heq")
        self.assertIsNone(reply["emission"])
        print("  congr_arg_heq", issue)
