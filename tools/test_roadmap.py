"""Isolated tests for the roadmap validator using synthetic ledgers."""

import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory

from tools import roadmap


def task(name, *deps, **fields):
    return {
        "id": name,
        "title": f"Test {name}",
        "priority": "P0",
        "milestone": "Release" if name == "V01" else "v0.1",
        "dependencies": list(deps),
        "status": "Pending",
        "acceptance": "All examples pass",
        "verify": "python3 -m unittest",
        "evidence": "",
        "commit": "",
        "issues": "",
        "weight": 1,
        **fields,
    }


class RoadmapTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.ledger = self.root / roadmap.LEDGER
        self.ledger.parent.mkdir(parents=True)
        (self.root / "record.txt").write_text("Verification passed", encoding="utf-8")
        self.record = {"commit": "a" * 40, "evidence": "record.txt"}

    def write(self, *rows):
        with self.ledger.open("w", encoding="utf-8") as stream:
            for row in rows:
                print("[[task]]", file=stream)
                for key, value in row.items():
                    print(f"{key} = {json.dumps(value)}", file=stream)

    def report(self, *rows):
        self.write(*rows)
        return roadmap.load(self.root)[1]

    def cli(self, *args):
        with redirect_stdout(io.StringIO()) as output:
            roadmap.main(args, root=self.root)
        return output.getvalue()

    def test_parallel_work_remaining_weight_and_ties(self):
        rows = [
            task("B01", status="Done", weight=40, **self.record),
            task("QA01", "B01", status="Ready", weight=3),
            task("A01", "B01", weight=2),
            task("A02", "A01"),
            task("D01", "B01", priority="P1", weight=80),
            task("V01", "QA01", "A02", weight=2),
        ]
        summary = self.report(*rows)
        self.assertEqual(summary, self.report(*reversed(rows)))
        self.assertEqual(summary["critical_path"], ["A01", "A02", "V01"])
        self.assertEqual(summary["critical_weight"], 5)
        self.assertEqual(summary["actionable_p0"], ["A01", "QA01"])
        self.assertEqual(summary["eligible_pending"], ["A01", "D01"])
        self.assertEqual(summary["by_priority"]["P0"], 5)
        self.assertEqual(summary["by_status"]["Pending"], 4)
        self.assertEqual(summary["p0_done"], 1)
        rows[1]["weight"] = 4
        self.assertEqual(self.report(*rows)["critical_path"], ["QA01", "V01"])

    def test_invalid_graphs(self):
        for rows, reason in [
            ([task("V01"), task("V01")], "Duplicate"),
            ([task("V01", "X01")], "unknown dependency"),
            ([task("V01", "V01")], "cycle"),
            ([task("A01", "V01"), task("V01", "A01")], "cycle"),
            ([task("X01"), task("V01")], "does not require"),
            ([task("X01", priority="P1"), task("V01", "X01")], "optional"),
            ([task("X01")], "V01"),
            ([task("V01", priority="P2")], "P0"),
        ]:
            with self.subTest(rows=rows), self.assertRaisesRegex(ValueError, reason):
                self.report(*rows)

    def test_only_done_satisfies_dependencies(self):
        for status in ("Ready", "In Progress", "Implemented", "Verified", "Done"):
            release = task("V01", "A01", status=status, **self.record)
            with self.subTest(status=status), self.assertRaisesRegex(ValueError, "until A01"):
                self.report(task("A01", status="Verified", **self.record), release)
            summary = self.report(task("A01", status="Done", **self.record), release)
            self.assertEqual(summary["critical_weight"], int(status != "Done"))
        self.assertEqual(summary["critical_path"], [])
        self.assertEqual(summary["actionable_p0"], [])

    def test_schema_status_and_evidence_checks(self):
        (self.root / "empty.txt").touch()
        for fields in [
            {"unknown": "unexpected field"},
            {"weight": True},
            {"weight": 0},
            {"title": ""},
            {"priority": "low"},
            {"milestone": "v2"},
            {"status": "Started"},
            {"dependencies": "B01"},
            {"status": "Deferred", "issues": "Cannot defer P0"},
            {"status": "Blocked", "issues": " "},
            {"status": "Implemented"},
            {"status": "Verified", "commit": "a" * 40},
            {"status": "Done", **self.record, "commit": "1234567"},
            *(
                {"status": "Done", **self.record, "evidence": path}
                for path in (
                    "missing.txt",
                    "empty.txt",
                    "docs",
                    "../record.txt",
                    str(self.root / "record.txt"),
                )
            ),
        ]:
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                self.report(task("V01", **fields))
        deferred = task("X01", priority="P2", status="Deferred")
        with self.assertRaisesRegex(ValueError, "issues"):
            self.report(task("V01"), deferred)
        deferred["issues"] = "Outside the release scope"
        blocked = task("V01", status="Blocked", issues="Awaiting the release host")
        self.assertEqual(self.report(blocked, deferred)["actionable_p0"], [])

    def test_graph_export(self):
        self.write(task("V01", "B01"), task("B01", title='Read "the proof"'))
        graph = self.cli("--dot")
        self.assertIn("B01 -> V01", graph)
        self.assertIn(json.dumps('B01 Read "the proof"'), graph)
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            self.cli("--task", "B01", "--dot")

    def test_cli_summary_full_json_and_lookup(self):
        self.write(task("V01", "B01"), task("B01"))
        self.assertIn("B01 -> V01", self.cli())
        self.assertIn("Test B01", self.cli("--task", "B01"))
        report = json.loads(self.cli("--json"))
        self.assertEqual(report["tasks"], [task("B01"), task("V01", "B01")])
        selected = json.loads(self.cli("--task", "B01", "--json"))
        self.assertEqual(selected["summary"], report["summary"])
        self.assertEqual(selected["tasks"], [task("B01")])
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            self.cli("--task", "missing")
        self.assertEqual(error.exception.code, 2)
