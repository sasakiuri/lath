"""Offline mutations of the zeta23 physical inventory and dependency checks."""

import json
from types import SimpleNamespace
import unittest

from tests.formal_audit import encode
from tests.formal_reference import ROOT
from tests.formal_zeta_library import check_tactic, closures, compare_edges, observation_modules
from tests.formal_zeta_rebuild import (compare_entry, module_report, reference, source_files)
from tests.qualification_rp10 import same_inputs
from tools.formal_projects import digest
from tools.formal_zeta import COMPLETE, TARGETS, fingerprint
from tools.recover_zeta import RECORDS, TACTIC, TACTIC_IMPORTS


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / "docs/evidence/RP10-library.json").read_bytes())

    def test_inventory(self):
        data = self.record
        self.assertEqual(fingerprint(data["records"]), RECORDS)
        imports = {name: value["imports"] for name, value in data["modules"].items()}
        self.assertEqual(fingerprint({**imports, TACTIC: TACTIC_IMPORTS}), COMPLETE)
        project = SimpleNamespace(modules=[*imports, TACTIC], library=[TACTIC])
        self.assertEqual(observation_modules(project), tuple(imports))
        project.modules.remove("Solution")
        with self.assertRaisesRegex(ValueError, "Missing zeta23 module"):
            observation_modules(project)
        unique = set()
        for module, info in data["modules"].items():
            rows = data["records"][module]
            self.assertEqual((len(rows), digest(encode(rows))), (info["count"], info["recordsSHA256"]))
            unique.update(rows)
        self.assertEqual(unique, data["axioms"].keys())
        self.assertEqual(len(unique), 6108)
        self.assertEqual(sum(len(group) for group in data["records"].values()), 6148)

    def test_manuscripts(self):
        data = self.record
        imports = {name: value["imports"] for name, value in data["modules"].items()}
        imports[TACTIC] = TACTIC_IMPORTS
        names = [m for m in imports if m.startswith("Zeta23.")]
        project = SimpleNamespace(modules=list(imports), library=names)
        self.assertEqual(reference(project, imports), data)
        self.assertEqual(len(source_files(project)), 188)
        with self.assertRaisesRegex(ValueError, "Different import graph"):
            reference(project, dict(imports, Solution=["Challenge"]))
        names.remove(TACTIC)
        with self.assertRaisesRegex(ValueError, "unexpected library manuscript"):
            source_files(project)

    def test_starting_sources(self):
        project = SimpleNamespace(revision="pin", manifest="lock", library=["M"],
                                  interfaces=["I"], import_roots=["M", "I", "Solution", "Challenge"])
        files = {"M.lean": b"module"}
        solution = {"source": "new", "imports": ["M"]}
        baseline = dict(upstream="pin", lock="lock", retained=["M", "I"], generated=solution,
                        objects=dict.fromkeys(project.import_roots, "hash"), built=project.import_roots,
                        staged={"M.lean": digest(b"module")}, comparator={"targets": list(TARGETS)})
        same_inputs(baseline, project, files, solution)
        for change in (dict(lock="other"), dict(upstream="old"), dict(retained=["I"]),
                       dict(built=[*project.import_roots, "I"]), dict(objects={"M": "hash"}),
                       dict(comparator={"targets": list(reversed(TARGETS))}),
                       dict(staged={"M.lean": digest(b"donor")}),
                       dict(generated=dict(solution, imports=["Challenge"]))):
            with self.subTest(field=list(change)):
                with self.assertRaisesRegex(ValueError, "Different starting|Different entry"):
                    same_inputs(dict(baseline, **change), project, files, solution)

    def test_entry_comparison(self):
        library = self.record
        original = library["tactic"]
        empty = dict(original, declarations=[])
        remaining = library["origins"]
        count = len(original["declarations"])
        before = dict(remaining, owned=remaining["owned"] + count,
                      occurrences=remaining["occurrences"] + count)
        audit = dict(modules={TACTIC: module_report(original)}, localDeclarations=before["owned"],
                     graphSHA256=library["targetSHA256"])
        after = dict(audit, modules={TACTIC: module_report(empty)}, localDeclarations=remaining["owned"])
        common = dict(challenge=[], observed=[], definitions={}, definitionsSHA256="ref",
                      proofs=["one"], upstreamProofs={}, comparator={})
        entry = dict(common, audit=audit, origins=before)
        candidate = dict(common, audit=after, origins=remaining)
        compare_entry(entry, candidate, library)
        for change in (dict(origins=before), dict(audit=audit), dict(proofs=["other"]),
                       dict(audit=dict(after, graphSHA256="other")), dict(comparator=None)):
            with self.assertRaisesRegex(ValueError, "Different|Changed"):
                compare_entry(entry, dict(candidate, **change), library)
        with self.assertRaisesRegex(ValueError, "Different entry"):
            compare_entry(dict(entry, audit=after), candidate, library)

    def test_elaboration_tools(self):
        original = self.record["tactic"]
        candidate = dict(original, declarations=[])
        helper = original["declarations"][0]
        row = dict(module="Solution", dependencies=[])
        check_tactic(original, candidate, {"target": row})
        for wrong in (original, dict(candidate, imports=[])):
            with self.assertRaisesRegex(ValueError, "Retained elaboration"):
                check_tactic(original, wrong, {})
        with self.assertRaisesRegex(ValueError, "Changed original"):
            check_tactic(candidate, candidate, {})
        for name, info in [(helper, row), ("target", dict(row, module=TACTIC)),
                           ("target", dict(row, dependencies=[helper]))]:
            with self.assertRaisesRegex(ValueError, "Dependency on omitted"):
                check_tactic(original, candidate, {name: info})

    def test_physical_edges(self):
        group = SimpleNamespace(declarations=[dict(display="t")],
                                dependencies=lambda _: [("A", 1)])
        record = dict(kind="theorem", unsafe=False, partial=False)
        info = dict(kind="theorem", dependencies=["A.1"])
        compare_edges(group, {"t": record}, {"t": info})
        for change in [dict(unsafe=True), dict(partial=True), dict(kind="definition")]:
            with self.assertRaisesRegex(ValueError, "Unreviewed declaration"):
                compare_edges(group, {"t": dict(record, **change)}, {"t": info})
        with self.assertRaisesRegex(ValueError, "Different operands"):
            compare_edges(group, {"t": record}, {"t": dict(info, dependencies=[])})

    def test_owners_axioms_and_target_graph(self):
        active = {"M": dict(declarations=["target", "extra"])}
        use = dict(module="M", kind="theorem", dependencies=["propext"])
        axiom = dict(module="Init", kind="axiom", dependencies=[])
        other = dict(module="M", kind="def", dependencies=[])
        graph = dict(target=use, propext=axiom, extra=other)
        reachable = dict(target=use, propext=axiom)
        used = dict(module="M", axioms=["propext"])
        collected = dict(target=used, extra=dict(module="M", axioms=[]))

        def check(reports=collected, seen=reachable, dependencies=graph):
            return closures(active, {"target", "extra"}, dependencies, reports, seen, ["target"])

        self.assertEqual(check(), {"target": ["propext"], "extra": []})
        with self.assertRaisesRegex(ValueError, "Incomplete axiom"):
            check(dict(target=used))
        for change in [dict(axioms=[]), dict(module="N")]:
            with self.assertRaisesRegex(ValueError, "Wrong axiom"):
                check(dict(collected, target=dict(used, **change)))
        with self.assertRaisesRegex(ValueError, "Wrong active owner"):
            check(dependencies=dict(graph, extra=dict(other, module="Foreign")))
        for seen in [dict(target=use), graph, dict(reachable, target=other)]:
            with self.assertRaisesRegex(ValueError, "Target dependencies"):
                check(seen=seen)
        for foreign in [dict(other, module="Challenge"), dict(other, kind="axiom")]:
            with self.assertRaisesRegex(ValueError, "Invalid dependency|Unapproved axiom"):
                check(dependencies=dict(graph, extra=foreign))
