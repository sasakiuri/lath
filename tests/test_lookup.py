"""Public lookup invariants independent of a provisioned Lean or release runner."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import batch, cold, goals, semantic


class LookupTests(unittest.TestCase):
    def test_same_ordered_typed_goals(self):
        self.assertEqual(goals.inventory(), goals.INVENTORY)
        data = goals.sources()
        self.assertEqual(len(data), 12201)
        self.assertEqual(sha256(data).hexdigest(), goals.SOURCES)
        queries = tuple(goals.goals())
        self.assertEqual(len({(q.case.domain, q.case.goal) for q in queries}), 100)
        self.assertEqual(len(queries), 100)
        self.assertEqual(goals.query(0), goals.query(1))
        self.assertEqual(json.loads(semantic.packet(-1)),
                         dict(version=2, id=1, method="capabilities", params={}))
        for serial, (q, source) in enumerate(zip(queries, json.loads(data), strict=True), 1):
            self.assertEqual(goals.query(serial), q)
            self.assertEqual(source, q.case.source())
            self.assertIn("by ?goal", source)
            self.assertIn(f"  show {q.case.goal}\n", source)
            frame = json.loads(semantic.packet(serial))
            self.assertEqual(frame, dict(version=2, id=serial+2, method="verify",
                                         params=dict(code=q.lean(), names=["query"],
                                                     search=["query"], budget=32)))
            self.assertIn(f": {q.case.goal} := {q.term}\n", q.lean())
            self.assertIn((q.lemma, q.term, []), list(semantic.expected(q)))
            self.assertNotIn("sorry", q.lean())
        for invalid in (-1, 101, False, 2.0):
            with self.assertRaises(ValueError):
                goals.query(invalid)

    def test_definitional_alternatives_and_premises(self):
        self.assertEqual(list(semantic.expected(goals.query(7))), [
            ("add_comm", "add_comm (x.mul 0) x", []), ("mul_one", "mul_one x", []),
            ("zero_add", "zero_add x", []),
        ])
        self.assertEqual(list(semantic.expected(goals.query(57))), [("mul_one", "mul_one x", [])])
        self.assertEqual(list(semantic.expected(goals.query(100))), [
            ("add_le_add", "add_le_add h0 h1", []),
            ("le_of_lt", None, ["x * y + w < z + x"]),
            ("le_trans", None, ["x * y + w ≤ ?b", "?b ≤ z + x", "ℝ"]),
        ])

    def test_changed_or_stale_input(self):
        with patch.object(goals, "inventory", return_value="0" * 64):
            with self.assertRaises(ValueError):
                goals.sources()
            with self.assertRaises(ValueError):
                semantic.packet(1)
        for line in ('{"version":2,"id":2,"result":{}}', '{"version":2,"id":3,"id":3,"result":{}}',
                     '{"version":2,"id":3,"result":{}}'):
            with self.assertRaises(ValueError):
                semantic.validate(line, 1)

    def test_refuse_before_launch(self):
        with TemporaryDirectory() as temp, patch.object(cold, "probe", return_value={
                "obstacles": ["insufficient memory"]}), patch.object(semantic, "launch") as launch:
            root = Path(temp)
            with self.assertRaisesRegex(ValueError, "Unqualified"):
                batch.run(root, root / "local", "local")
            with self.assertRaisesRegex(ValueError, "Unqualified"):
                semantic.run(root, root, root / "semantic")
            launch.assert_not_called()
