"""Non-scoring public project boundary tests for section C."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import cold, project, project_evidence as evidence, public_project


class ProjectEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = evidence.pinned()
        cls.rows = evidence.catalog(cls.files, evidence.order())

    def test_semantic_inventory(self):
        rows = self.rows
        self.assertEqual(len(rows), 1000)
        self.assertEqual(len({c.identifier for c in rows}), 1000)
        self.assertEqual(len({c.lean_name for c in rows}), 1000)
        self.assertEqual(rows[62].closure, (2, 22))
        self.assertEqual(rows[67].closure, (2, 42))
        self.assertEqual(rows[222].closure, (2, 22, 62, 202))
        self.assertEqual(rows[0].span, (0, 72))
        self.assertEqual(evidence.projection(rows, 0)["origins"][0]["projected"], [0, 79])
        covered = set()
        for names, code in evidence.originals(rows):
            self.assertEqual(len(names), len(set(names)))
            self.assertEqual(code.count("theorem "), len(names))
            self.assertNotIn("sorry", code)
            self.assertNotIn("admit", code)
            covered.update(names)
        self.assertEqual(covered, {r.lean_name for r in rows})
        for i, row in enumerate(rows):
            span = self.files[row.path].encode()[slice(*row.span)]
            self.assertTrue(span.endswith(b"end\n"))
            self.assertTrue(span.startswith(f"lemma {row.name}\n".encode()))
            for j in row.direct:
                self.assertLess(j, i)
                self.assertIn(self.rows[j].lean_name, row.original)

    def test_unchecked_edit_and_affected_projections(self):
        for job, index, expected in (("leaf", 19, {19}), ("dependency", 10, set(range(10, 20)))):
            name, updated = public_project.edit(job, 0)
            changed = {**self.files, name: updated}
            with self.assertRaises(ValueError):
                evidence.catalog(changed, evidence.order())
            new = evidence.catalog(changed, evidence.order(), changed=index)
            self.assertEqual({i//20 for i in range(1000)
                              if evidence.projection(self.rows, i) != evidence.projection(new, i)},
                             expected)
            self.assertEqual([r.name for r in self.rows], [r.name for r in new])

    def test_parse_every_claim_exactly_once(self):
        body = b'"a":{"text":"quoted \\"b\\":{ "},"b":{"id":2}'
        raw = evidence.PREFIX + body + evidence.AFTER + b'}}}}'
        found = {}
        view = evidence.read_parts(raw, ("b", "a"), found.__setitem__)
        self.assertEqual(view["result"]["assessment"]["claims"], {})
        self.assertEqual(found, {"a": {"text": 'quoted "b":{ '}, "b": {"id": 2}})
        for bad in (raw[:-1], raw + b"{}", raw.replace(b'"a":', b'"a":{},"a":'),
                    raw.replace(b'"id":2', b'"id":2,"id":2'), raw.replace(b'"b":', b'"c":'),
                    raw.replace(b'"claims":{', b'"claims":{},"claims":{'),
                    raw.replace(b'"claims":{', b'"claims":null')):
            with self.assertRaises(ValueError):
                evidence.read_parts(bad, ("a", "b"), lambda *args: None)

    def test_no_original_without_accepted_lean(self):
        class Rejection:
            def request(self, method, params):
                return {"status": "audit_failed", "diagnostics": ["missing original"]}

        with TemporaryDirectory() as temp:
            with self.assertRaisesRegex(AssertionError, "missing original"):
                evidence.independent(Rejection(), self.rows[:20], Path(temp))
            self.assertTrue((Path(temp) / "reference-00.lean").is_file())

    def test_collector_refuses_before_project_or_lean(self):
        with TemporaryDirectory() as temp, patch.object(cold, "probe", return_value={
                "obstacles": ["wrong host"]}), patch.object(project, "prepare") as setup:
            root = Path(temp)
            with self.assertRaisesRegex(ValueError, "Unqualified"):
                project.run(root, root, root / "output")
            setup.assert_not_called()
