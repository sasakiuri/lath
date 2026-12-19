"""Public controls for candidate input checks. No credentials, signatures or release verdict."""

from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

from tools import candidate as c


class CandidateTests(TestCase):
    def test_installation_space_before_dispatch(self):
        files = {"bin": {}, "bin/host": {"size": 4097}, "notice": {"size": 1}}
        stats = SimpleNamespace(f_frsize=4096, f_bavail=5, f_files=50, f_favail=4)
        with patch.object(c.os, "statvfs", return_value=stats):
            self.assertEqual(c.installation_space(files, "/tmp")["treeEstimate"], 5 * 4096)
            stats.f_favail = 3
            with self.assertRaisesRegex(ValueError, "inodes"):
                c.installation_space(files, "/tmp")
            stats.f_favail = 4
            stats.f_bavail = 4
            with self.assertRaisesRegex(ValueError, "space"):
                c.installation_space(files, "/tmp")

    def test_guard_serializes_rebuilds_and_public_installations(self):
        with TemporaryDirectory() as temp, patch.object(c.rebuild, "gettempdir", return_value=temp), \
                patch.object(c.rebuild, "revision", return_value=self.snapshot["sourceCommit"]), \
                patch.object(c, "snapshot", return_value=self.snapshot), \
                patch.object(c, "installation_space") as capacity, \
                patch.object(c.subprocess, "run") as run:
            with c.rebuild.installation_slot():
                with self.assertRaisesRegex(ValueError, "Another"):
                    c.walkthrough(Path(temp), "A05")
                output = Path(temp) / "new"
                with self.assertRaisesRegex(ValueError, "Another"):
                    c.rebuild.run(output)
                self.assertFalse(output.exists())
            capacity.side_effect = ValueError("Insufficient temporary space")
            with self.assertRaisesRegex(ValueError, "space"):
                c.walkthrough(Path(temp), "Q01")
            run.assert_not_called()
            capacity.side_effect = None
            capacity.return_value = {}
            run.side_effect = subprocess.CalledProcessError(2, ["test"])
            with self.assertRaises(subprocess.CalledProcessError):
                c.walkthrough(Path(temp), "Q01")
            run.assert_called_once()
            with c.rebuild.installation_slot() as free:
                self.assertEqual(free, Path(temp))

    def test_no_changed_snapshot_or_unknown_suite(self):
        with TemporaryDirectory() as temp, patch.object(c.rebuild, "gettempdir", return_value=temp), \
                patch.object(c, "snapshot", side_effect=[self.snapshot, {}]), \
                patch.object(c, "installation_space", return_value={}), \
                patch.object(c.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "Unexpected"):
                c.walkthrough(Path(temp), "other")
            run.assert_not_called()
            with self.assertRaisesRegex(ValueError, "changed"):
                c.walkthrough(Path(temp), "A05")
            run.assert_called_once()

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
                c.verify_matrix({"matrix": incomplete}, {}, {}, {})

    def test_public_binaries_include_every_shared_input_once(self):
        matrix = c.public_matrix(c.roadmap.load()[0])
        host = "target/release/lath-preview"

        def inventory(paths, tools):
            self.assertEqual(paths.count(host), 1)
            self.assertEqual(tools.count("lean"), 1)
            return {k: c.digest(k.encode()) for k in ("python", *paths, *tools)}

        with patch.object(c.qualify, "binary_hashes", side_effect=inventory) as check:
            pins = c.public_binaries(matrix)
            check.assert_called_once()
        self.assertEqual(set(pins), {k for k, row in matrix.items() if row.get("suite")})
        self.assertEqual(pins["U03"][host], pins["U02"][host])
        self.assertNotIn(host, pins["A03"])
        self.assertIn("python", pins["E01"])
        with self.assertRaisesRegex(ValueError, "Empty"):
            c.public_binaries({"absent": {"suite": None}})
        matrix["U03"]["suite"]["binaries"] = ("lean",)
        with self.assertRaisesRegex(ValueError, "Ambiguous"):
            c.public_binaries(matrix)

    def test_matrix_rejects_drift_before_during_and_after_verification(self):
        matrix = {"E01": {"suite": {"binaries": (), "executables": ()}}}
        revision = self.snapshot["sourceCommit"]
        snapshot = dict(self.snapshot, matrix=matrix)
        original = {"E01": {"python": "a" * 64}}
        changed = {"E01": {"python": "b" * 64}}
        with patch.object(c.rebuild, "revision", return_value=revision), \
                patch.object(c, "public_matrix", return_value=matrix), \
                patch.object(c, "public_binaries") as inspect, patch.object(c.qualify, "verify"):
            for index in (None, 0, 1, 2):
                observations = [original, original, original]
                if index is not None:
                    observations[index] = changed
                before, report, after = observations
                inspect.side_effect = [before, after]
                raw = c.encode({"manifest": {"baseCommit": revision, "binaries": report["E01"]}})
                args = snapshot, {"E01": raw}, {"E01": c.digest(raw)}, original
                if index is None:
                    c.verify_matrix(*args)
                else:
                    with self.subTest(index=index), self.assertRaisesRegex(ValueError, "changed|Changed"):
                        c.verify_matrix(*args)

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
