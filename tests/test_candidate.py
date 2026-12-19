"""Public controls for candidate input checks. No credentials, signatures or release verdict."""

from copy import deepcopy
from dataclasses import replace
import json
from unittest import TestCase
from unittest.mock import patch

from tools import candidate as c


class CandidateTests(TestCase):
    def test_matrix_is_derived_from_ledger(self):
        tasks, _ = c.roadmap.load()
        matrix = c.public_matrix(tasks)
        self.assertEqual(set(matrix), {k for k, t in tasks.items() if t["priority"] == "P0"}
                         - {"Q04", "C01", "C02", "C03", "C04", "C05", "V01"})
        self.assertEqual({k for k, v in matrix.items() if "suite" not in v},
                         {"B01", "B02", "B03", "S01"})
        for key in ("E01", "U01", "U02", "U03", "U04", "Q01"):
            self.assertEqual(matrix[key]["suite"]["cases"], c.qualify.SUITES[key].cases)
        self.assertFalse({"S04", "E02"} & matrix.keys())
        with patch.dict(c.qualify.SUITES, {"Q01": replace(c.qualify.SUITES["Q01"], cases=())}):
            with self.assertRaisesRegex(ValueError, "Empty"):
                c.public_matrix(tasks)
        with patch.dict(c.qualify.SUITES):
            del c.qualify.SUITES["U04"]
            incomplete = c.public_matrix(tasks)
            with self.assertRaisesRegex(ValueError, "Unregistered"):
                c.verify_matrix({"matrix": incomplete}, {}, {})

    def test_no_plan_without_authentication(self):
        with patch.object(c.plan, "verify_packet") as check, self.assertRaises(ValueError):
            c.signed_plan("not a credential")
        check.assert_called_once()

    def setUp(self):
        self.snapshot = {
            "sourceCommit": "1" * 40,
            "matrix": {"E01": {"command": "test"}},
            "sources": {"docs/release/linux-build.json": "2" * 64,
                        "crates/lath/package-imports.sha256": "3" * 64, "lath.lock": "4" * 64},
            "installed": {"bin/lath": {"sha256": "5" * 64},
                          "lib/lath/bin/lean": {"sha256": "6" * 64}},
            "dependencies": {"example": "7" * 64},
        }
        self.plan = {"policy": {"policy": "8" * 64}, "platforms": {"linux-x86_64": {}}}

    def test_public_identity_binds_inputs_and_support_matrix(self):
        baseline = c.identity(self.snapshot, self.plan)
        c.readonly(self.snapshot, deepcopy(self.snapshot))
        for section in ("sources", "installed", "dependencies", "matrix"):
            changed = deepcopy(self.snapshot)
            changed[section]["added"] = "mutation"
            self.assertNotEqual(baseline, c.identity(changed, self.plan))
            with self.assertRaises(ValueError):
                c.readonly(self.snapshot, changed)
        changed = dict(self.plan, policy={})
        self.assertNotEqual(baseline, c.identity(self.snapshot, changed))
        self.plan["platforms"]["macos-arm64"] = {}
        with self.assertRaisesRegex(ValueError, "native"):
            c.identity(self.snapshot, self.plan)

    def test_build_substitution_and_reuse(self):
        tree = dict(self.snapshot)
        del tree["matrix"]
        inventory = c.digest((json.dumps(tree, sort_keys=True, indent=2) + "\n").encode())
        first = dict(candidate=c.digest(c.encode(c.identity(self.snapshot, self.plan))),
                     platform="linux-x86_64", native=True, clean=True, inventory=inventory,
                     runner="a" * 64, walkthrough="b" * 64, notices="c" * 64, independence="d" * 64)
        second = dict(first, runner="e" * 64, walkthrough="f" * 64)
        c.builds(self.snapshot, self.plan, [first, second])
        for change in (dict(native=1), dict(clean=False), dict(candidate="9" * 64),
                       dict(inventory="1" * 64), dict(platform="other"), dict(runner=first["runner"]),
                       dict(walkthrough=first["walkthrough"]), dict(independence="0" * 64)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                c.builds(self.snapshot, self.plan, [first, dict(second, **change)])
        with self.assertRaises(ValueError):
            c.builds(self.snapshot, self.plan, [first])
