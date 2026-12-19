"""Keep development milestones independent from the release decision."""

from contextlib import redirect_stdout
from copy import deepcopy
import io
import subprocess
import unittest
from unittest.mock import patch

from tools import decision, roadmap


class DevelopmentTests(unittest.TestCase):
    def setUp(self):
        self.tasks, self.summary = roadmap.load()

    def test_disjoint_scopes_cover_all_mandatory_tasks(self):
        release = {k for k, row in self.tasks.items()
                   if row["priority"] == "P0" and row["milestone"] == roadmap.RELEASE}
        self.assertEqual(release, set("B03 A05 Q01 Q04 C01 C02 C03 C04 C05 V01".split()))
        self.assertEqual(self.summary["development"]["total"], 32)
        self.assertEqual(self.summary["release_only"]["total"], len(release))
        self.assertEqual(self.summary["by_priority"]["P0"], 42)
        self.assertEqual(sum(self.summary[group]["done"] for group in ("development", "release_only")),
                         self.summary["p0_done"])
        self.assertEqual(set(self.tasks["Q04"]["dependencies"]), {"Q01", "B03"})
        self.assertEqual(set(self.tasks["E01"]["dependencies"]), {"B02"})
        self.assertEqual(len(decision.coverage(self.tasks)), 15)

    def test_feature_progress_and_display_follow_dependencies(self):
        tasks = deepcopy(self.tasks)
        tasks["H01"]["status"] = "Ready"
        tasks["H02"]["status"] = "Pending"
        summary = roadmap.summarize(tasks)
        features = summary["features"]
        self.assertEqual(tuple(features), roadmap.FEATURES)
        self.assertEqual(features["v0.9"]["actionable"], ["H01"])
        self.assertEqual(features["v0.9"]["remaining"], ["H01", "H02"])
        with patch.object(roadmap, "load", return_value=(tasks, summary)), \
                redirect_stdout(io.StringIO()) as output:
            roadmap.main(["--features"])
        text = output.getvalue()
        self.assertLess(text.index("v0.9"), text.index("v0.10"))
        self.assertIn("Pending after H01", text)
        self.assertNotIn("Q04", text)
        tasks["H01"]["status"] = "Done"
        after = roadmap.summarize(tasks)
        self.assertEqual(after["features"]["v0.9"]["actionable"], ["H02"])
        self.assertEqual(after["features"]["v0.9"]["done"], 1)
        for field in ("development", "release_only", "actionable_p0", "critical_path"):
            self.assertEqual(after[field], summary[field])

    def test_feature_tasks_stay_independent_of_release(self):
        tasks = deepcopy(self.tasks)
        tasks["H02"]["status"] = "Pending"
        tasks["H02"]["dependencies"].append("Q04")
        with self.assertRaisesRegex(ValueError, "outside development"):
            roadmap.summarize(tasks)
        tasks = deepcopy(self.tasks)
        tasks["H01"]["priority"] = "P0"
        with self.assertRaisesRegex(ValueError, "must be P2"):
            roadmap.summarize(tasks)

    def test_cannot_hide_work_or_add_a_release_dependency(self):
        altered = deepcopy(self.tasks)
        altered["U04"]["dependencies"].append("B03")
        with self.assertRaisesRegex(ValueError, "depends on release"):
            roadmap.summarize(altered)
        altered = deepcopy(self.tasks)
        altered["U04"]["milestone"] = "Post-1.0"
        with self.assertRaisesRegex(ValueError, "postponed"):
            roadmap.summarize(altered)

    def test_ledger_exit_is_independent_of_release_approval(self):
        # Exercise the two decisions on an in-memory graph without changing task records on disk.
        tasks = deepcopy(self.tasks)
        for row in tasks.values():
            if row["priority"] == "P0":
                row["status"] = "Pending" if row["milestone"] == roadmap.RELEASE else "Done"
        self.assertIn("V01", decision.pending(tasks, final=True))
        with patch.object(roadmap, "load", return_value=(tasks, roadmap.summarize(tasks))), \
                redirect_stdout(io.StringIO()) as text:
            roadmap.main(["--development"])
        self.assertIn("32/32", text.getvalue())
        for state in ("Blocked", "Pending", "Implemented", "Verified"):
            tasks["U04"]["status"] = state
            with self.subTest(state=state), redirect_stdout(io.StringIO()), \
                    patch.object(roadmap, "load", return_value=(tasks, roadmap.summarize(tasks))), \
                    self.assertRaises(SystemExit) as error:
                roadmap.main(["--development"])
            self.assertEqual(error.exception.code, 3)

    def test_development_target_runs_regressions_without_public_qualification(self):
        recipe = subprocess.check_output(["make", "-n", "check-development"],
                                         cwd=roadmap.ROOT, text=True)
        for check in ("unittest discover", "tests.lean_integration", "tests.lean_semantic",
                      "tests.lean_worker", "cargo test --locked", "tests.rust_differential",
                      "tests.rust_lean", "tools/roadmap.py --development"):
            self.assertIn(check, recipe)
        for excluded in ("-m benchmarks", "tools/install.py", "rebuild_offline", "tools/qualify.py run"):
            self.assertNotIn(excluded, recipe)
