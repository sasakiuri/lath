"""Offline negative controls for project evidence, independent of the big builds."""

from copy import deepcopy
from dataclasses import replace
from io import StringIO
import json
import unittest

from tests.formal_audit import (check_comparator, printed_axioms, proof_boundary, read_records,
                                reconcile)
from tests.formal_reference import name_array
from tools.formal_projects import ANTHROPIC


SMALL = replace(ANTHROPIC, library=("Example",), targets=("Solution.one",))


class SupportingProofs(unittest.TestCase):
    def test_stop_only_at_named_helpers(self):
        def row(*deps):
            return dict(kind="theorem", dependencies=list(deps))

        graph = {"main": row("helper", "shared"), "helper": row("shared", "aux"),
                 "shared": row("aux"), "aux": row(), "other": row()}

        def inspect():
            return proof_boundary(graph, ("main", "other"), ("helper",))

        original = inspect()
        self.assertEqual(original["main"]["helpers"], ["helper"])
        self.assertEqual(original["other"]["helpers"], [])
        self.assertEqual(graph["helper"]["dependencies"], ["shared", "aux"])
        graph["helper"] = row("other")
        self.assertEqual(inspect(), original)
        graph["shared"] = row("other")
        self.assertNotEqual(inspect(), original)
        for invalid in ((), ("helper", "helper"), ("missing",), ("main",)):
            with self.assertRaises(ValueError):
                proof_boundary(graph, ("main",), invalid)
        graph["helper"]["kind"] = "axiom"
        with self.assertRaisesRegex(ValueError, "Missing supporting theorem"):
            inspect()


def records(groups):
    stream = StringIO()
    for tag, values in zip(("module", "target", "dependency"), groups):
        for record in values:
            print("Lath." + tag, json.dumps(record), file=stream)
    stream.seek(0)
    return read_records(stream)


def sample():
    [name] = SMALL.targets
    result = dict(name=name, module="Solution", statement="P", levelParams=[], instances=[],
                  typeExpr={"root": 0, "nodes": [dict(kind="const", name="P", levels=[])]},
                  proofDependencies=["proof"], typeDependencies=["P"], axioms=["propext"])
    modules = [dict(name="Solution", imports=["Example", "Statement"], declarations=[name]),
               dict(name="Example", imports=["Statement"], declarations=["proof"]),
               dict(name="Statement", imports=["Init"], declarations=["P"])]
    solution = records((modules, [result], [
        dict(name=name, module="Solution", kind="theorem", dependencies=["P", "proof"]),
        dict(name="P", module="Statement", kind="def", dependencies=[]),
        dict(name="proof", module="Example", kind="theorem", dependencies=["P", "propext"]),
        dict(name="propext", module="Init", kind="axiom", dependencies=[]),
    ]))
    challenge = records(([dict(name="Challenge", imports=["Statement"], declarations=[name])],
                         [dict(result, module="Challenge", proofDependencies=["sorryAx"],
                               axioms=["sorryAx"])], []))
    return solution, challenge, {name: ["propext"]}


class EvidenceControls(unittest.TestCase):
    def test_large_names(self):
        self.assertEqual(name_array(["One", "Two"]), "#[`One, `Two]")
        names = [f"OAI.Project.M{i}" for i in range(2924)]
        term = name_array(names)
        self.assertEqual(term.split('"')[1].split(" "), names)
        for key in ("M..Foreign", "A B", "A.3", 'M"', "M\\A", "N\n#eval", "_root_.7"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Unsupported module"):
                name_array(names + [key])

    def test_source_headers_and_proof_dependencies(self):
        solution, challenge, printed = sample()
        modules = solution[0]
        modules["Solution"]["imports"].append("Exports")
        modules["Exports"] = dict(name="Exports", imports=["Init", "Init", "Mathlib.Tactic"],
                                  declarations=[])
        small = replace(SMALL, library=(*SMALL.library, "Exports"))
        headers = {m: list(v["imports"]) for m, v in {**modules, **challenge[0]}.items()}

        def inspect():
            return reconcile(small, solution, challenge, printed, headers=headers)

        self.assertEqual(inspect()["modules"]["Exports"]["reachable"], [])
        with self.assertRaisesRegex(ValueError, "Foreign import|Empty module"):
            reconcile(small, solution, challenge, printed)
        headers["Exports"].pop(0)
        with self.assertRaisesRegex(ValueError, "Changed imports of Exports"):
            inspect()
        headers["Exports"].insert(0, "Init")
        headers["Solution"].reverse()
        with self.assertRaisesRegex(ValueError, "Changed imports of Solution"):
            inspect()
        headers["Solution"].reverse()
        for name in ["Challenge", "Minimal.Main", "MathlibFake"]:
            headers["Exports"].append(name)
            modules["Exports"]["imports"].append(name)
            with self.assertRaisesRegex(ValueError, "Foreign import in Exports"):
                inspect()
            headers["Exports"].pop()
            modules["Exports"]["imports"].pop()
        extra = "PrimeNumberTheoremAnd.Wiener"
        headers["Exports"].append(extra)
        modules["Exports"]["imports"].append(extra)
        with self.assertRaisesRegex(ValueError, "Foreign import in Exports"):
            inspect()
        with self.assertRaisesRegex(ValueError, "Foreign import in Exports"):
            reconcile(small, solution, challenge, printed, headers=headers,
                      extra_imports=("PrimeNumberTheoremAnd",))
        reconcile(small, solution, challenge, printed, headers=headers, extra_imports=(extra,))
        with self.assertRaisesRegex(ValueError, "Project import listed as external"):
            reconcile(small, solution, challenge, printed, headers=headers,
                      extra_imports=(extra, small.challenge))
        headers["Exports"].pop()
        modules["Exports"]["imports"].pop()
        headers["Solution"].pop()
        modules["Solution"]["imports"].pop()
        with self.assertRaisesRegex(ValueError, "Unimported project module"):
            inspect()

    def test_typed_statement_and_inventory(self):
        solution, challenge, printed = sample()
        report = reconcile(SMALL, solution, challenge, printed)
        self.assertEqual((report["reachable"], report["localReachable"]), (4, 3))
        expected = challenge[1]["Solution.one"]
        expected["typeExpr"]["nodes"][0]["name"] = "Q"
        expected["typeDependencies"] = ["Q"]
        with self.assertRaisesRegex(ValueError, "Changed statement"):
            reconcile(SMALL, solution, challenge, printed)
        expected["instances"] = [0]
        with self.assertRaisesRegex(ValueError, "Malformed type"):
            reconcile(SMALL, solution, challenge, printed)

    def test_incomplete_or_foreign_evidence(self):
        original, challenge, printed = sample()
        for error, change in (
            ("Missing dependency", lambda m, t, g: g.pop("proof")),
            ("Forbidden dependency", lambda m, t, g: g["proof"].update(module="Challenge")),
            ("Wrong direct", lambda m, t, g: t["Solution.one"].update(proofDependencies=[])),
            ("Unexpected axiom", lambda m, t, g: g["proof"].update(kind="axiom")),
            ("Foreign import", lambda m, t, g: m["Solution"]["imports"].append("Challenge")),
            ("Unreachable", lambda m, t, g: g.update(extra=dict(g["propext"], name="extra"))),
            ("Incomplete", lambda m, t, g: t.clear()),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                solution = deepcopy(original)
                change(*solution)
                reconcile(SMALL, solution, challenge, printed)
        with self.assertRaisesRegex(ValueError, "Unexpected axiom"):
            reconcile(SMALL, original, challenge, {"Solution.one": []})

    def test_truncated_or_duplicate_logs(self):
        text = "'Solution.one' depends on axioms: [propext]\n"
        self.assertEqual(printed_axioms(SMALL, text), {"Solution.one": ["propext"]})
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            printed_axioms(SMALL, text + text)
        with self.assertRaisesRegex(ValueError, "Wrong Comparator build"):
            check_comparator(SMALL, "Your solution is okay!\n")
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            row = dict(name="Solution", imports=[], declarations=["Solution.one"])
            records(([row, row], [], []))
