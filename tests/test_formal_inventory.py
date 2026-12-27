"""The additional observers must also reject off-path damage."""

from copy import deepcopy
from io import StringIO
import json
from types import SimpleNamespace
import unittest

from tests.formal_audit import encode
from tests.formal_inventory import (audit_modules, audit_source, axiom_closures, compare_inventory,
                                    edges, exterior)
from tests.test_formal_declarations import example
from tools.formal_projects import ANTHROPIC, digest


def edge(name, kind="theorem", deps=(), module="Example"):
    return dict(name=name, kind=kind, module=module, dependencies=list(deps))


def inventory():
    data = example()
    name = data[-1]["display"]
    extra = "Example.unused"
    data[0]["count"] = 2
    data.append(dict(data[-1], name=["Example", "unused"], display=extra))
    graph = {name: edge(name), extra: edge(extra)}
    summaries = {k: dict(name=k, module="Example", axioms=[]) for k in graph}
    module = dict(name="Example", imports=data[0]["imports"], declarations=sorted(graph))
    pin = {"inventorySHA256": digest(encode(module))}
    baseline = {"audit": {"graphSHA256": digest(encode(graph[name])), "modules": {"Example": pin}}}
    project = SimpleNamespace(modules=("Example",), challenge="Task", targets=[name])
    return data, graph, summaries, baseline, project


def observe(data, graph, summaries, baseline, project):
    text = "".join(json.dumps(row) + "\n" for row in data)
    observed = audit_modules(project, StringIO(text), graph, summaries, baseline,
                             retained=project.modules)
    observed["exterior"] = exterior(graph, observed["declarations"], project.targets)
    return observed


class Inventories(unittest.TestCase):
    def test_unreached_helper_still_needs_evidence(self):
        args = inventory()
        report = observe(*args)
        self.assertEqual(report["graph"]["local"], 2)
        self.assertEqual(report["graph"]["targets"], 1)
        self.assertEqual(report["exterior"]["reachable"], 2)
        self.assertEqual(set(compare_inventory(report, report, [], {}).values()), {"identical"})
        for key, value in (("values", ["different"]), ("type", "different"), ("partial", True),
                           ("local", ["Extra"]), ("axioms", ["Classical.choice"])):
            changed = deepcopy(report)
            changed["declarations"]["Example.unused"][key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Changed declaration"):
                compare_inventory(report, changed, [], {})
        for index in (1, 2):
            changed = deepcopy(args)
            del changed[index]["Example.unused"]
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                observe(*changed)
        args[2]["Example.unused"]["axioms"].append("Quot.sound")
        with self.assertRaisesRegex(ValueError, "Wrong axiom"):
            observe(*args)

    def test_cycle_through_inductive_family(self):
        graph = {n["name"]: n for n in [
            edge("A", "inductive", ["make"]), edge("make", "ctor", ["A", "propext"]),
            edge("propext", "axiom", module="Init"), edge("isolated")]}
        roots = ["A", "make", "isolated"]
        self.assertEqual(axiom_closures(graph, roots, "Task"),
                         {"A": ["propext"], "make": ["propext"], "isolated": []})
        for bad, reason in ((edge("bad", "theorem", module="Task"), "Invalid"),
                            (edge("bad", "axiom"), "Unapproved"), (edge("bad"), "Unattached")):
            with self.assertRaisesRegex(ValueError, reason):
                axiom_closures(dict(graph, bad=bad), roots, "Task")
        del graph["propext"]
        with self.assertRaisesRegex(ValueError, "Missing"):
            axiom_closures(graph, roots, "Task")

    def test_changed_witness_or_boundary(self):
        before = observe(*inventory())
        after = deepcopy(before)
        name = "Example.first"
        record = after["declarations"][name]
        record["values"] = ["alternate"]
        witness = {name: {k: record[k] for k in ("values", "external", "local")}}
        self.assertEqual(compare_inventory(before, after, [], witness)[name], "separateProof")
        with self.assertRaisesRegex(ValueError, "Invalid alternative"):
            compare_inventory(before, after, ["Example"], witness)
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            compare_inventory(before, after, [], {name: {}})
        after["exterior"]["sha256"] = "changed"
        with self.assertRaisesRegex(ValueError, "external"):
            compare_inventory(before, after, [], witness)

    def test_two_observers_disagree(self):
        args = inventory()
        args[1]["Example.unused"]["dependencies"] = ["Example.first"]
        with self.assertRaisesRegex(ValueError, "Disagreeing operands"):
            observe(*args)
        args = inventory()
        args[0][-1]["unsafe"] = True
        with self.assertRaisesRegex(ValueError, "owner or kind"):
            observe(*args)

    def test_unapproved_axiom_and_import(self):
        for name in ("sorryAx", "unreviewed"):
            row = json.dumps({"name": "p", "module": "Example", "axioms": [name]})
            with self.assertRaisesRegex(ValueError, "axiom"):
                edges(StringIO("Lath.axioms " + row + "\n"))
        with self.assertRaisesRegex(ValueError, "Foreign"):
            audit_source(ANTHROPIC, ["Challenge"])
        self.assertNotIn("import Challenge", audit_source(ANTHROPIC, []))
