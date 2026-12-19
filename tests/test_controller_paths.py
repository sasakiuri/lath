"""Synthetic controller hierarchies only. No host limits or memberships change."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import performance as perf


class ControllerTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.supervisor = self.root / "users" / "runner"
        self.parent = self.root / "tests" / "private"
        self.current = "0::/users/runner"
        self.mounts = f"10 1 0:28 / {self.root} rw - cgroup2 cgroup rw"
        for path in (self.root, self.supervisor.parent, self.supervisor,
                     self.parent.parent, self.parent):
            self.group(path)
        read = perf.read_limit

        def text(path):
            if path == Path("/proc/self/cgroup"):
                return self.current
            if path == Path("/proc/self/mountinfo"):
                return self.mounts
            if path.name == "physical_package_id":
                return "0"
            if path.name == "core_id":
                return path.parent.parent.name.removeprefix("cpu")
            return read(path)

        self.enterContext(patch.object(perf, "CGROUP", self.root))
        self.enterContext(patch.object(perf, "read_limit", side_effect=text))
        self.enterContext(patch.object(perf.os, "sched_getaffinity", return_value=set(range(4))))
        self.enterContext(patch.object(perf.platform, "machine", return_value="x86_64"))

    def group(self, path):
        path.mkdir(exist_ok=True)
        for key, value in {
            "cgroup.controllers": "cpu memory cpuset", "cgroup.subtree_control": "cpu memory cpuset",
            "cgroup.procs": "", "cgroup.stat": "nr_descendants 0", "cgroup.type": "domain",
            "cgroup.events": "populated 0", "cpu.max": "400000 100000",
            "memory.max": str(32 * perf.GIB), "memory.peak": "0", "cpuset.cpus.effective": "0-3,6",
        }.items():
            (path / key).write_text(value)

    def test_supervisor_cannot_hide_a_lower_limit(self):
        self.assertFalse(perf.probe()["obstacles"])
        (self.supervisor.parent / "memory.max").write_text(str(16 * perf.GIB))
        self.assertTrue(perf.probe()["obstacles"])

    def test_controls_on_both_paths(self):
        profile = perf.probe(self.parent)
        self.assertFalse(profile["obstacles"])
        levels = profile["observations"]["levels"]
        self.assertEqual(set(levels), {"/", "/users", "/users/runner", "/tests", "/tests/private"})
        for path in (self.root, self.parent.parent, self.parent, self.supervisor.parent, self.supervisor):
            for key, value in (("cpu.max", "399999 100000"), ("memory.max", str(32 * perf.GIB - 1)),
                               ("memory.max", ""), ("cpu.max", "max 0"), ("cgroup.type", "threaded"),
                               ("cpuset.cpus.effective", "0-2,4"), ("cpuset.cpus.effective", "3-0")):
                with self.subTest(path=path, key=key):
                    file = path / key
                    original = file.read_text()
                    file.write_text(value)
                    self.assertTrue(perf.probe(self.parent)["obstacles"])
                    file.unlink()
                    self.assertTrue(perf.probe(self.parent)["obstacles"])
                    file.write_text(original)
        self.assertFalse(perf.probe(self.parent)["obstacles"])

    def test_unified_root_and_inherited_controller(self):
        for key in ("cgroup.type", "cgroup.events", "cpu.max", "memory.max", "memory.peak"):
            (self.root / key).unlink()
        self.assertFalse(perf.probe(self.parent)["obstacles"])
        (self.parent.parent / "cgroup.subtree_control").write_text("cpuset memory")
        (self.parent / "cpu.max").unlink()
        (self.parent / "cgroup.subtree_control").write_text("cpuset memory")
        self.assertFalse(perf.probe(self.parent)["obstacles"])
        (self.parent.parent / "cpu.max").write_text("300000 100000")
        self.assertTrue(perf.probe(self.parent)["obstacles"])

    def test_unknown_limits_or_misdirected_accounting(self):
        for key in ("memory.peak", "cgroup.subtree_control", "cgroup.controllers"):
            file = self.parent / key
            value = file.read_text()
            file.unlink()
            self.assertTrue(perf.probe(self.parent)["obstacles"])
            file.write_text(value)
        (self.root / "alias").symlink_to(self.parent)
        for path in (self.root, self.supervisor, self.supervisor.parent, self.root / "alias",
                     self.root.parent, self.root / "gone"):
            self.assertTrue(perf.probe(path)["obstacles"])
        for current in (None, "0::/../outside", "0:://", "1:cpu:/x", "0::/a\n0::/b", "0::/missing"):
            self.current = current
            self.assertTrue(perf.probe(self.parent)["obstacles"])
        self.current = "0::/users/runner"
        valid = self.mounts
        for mounts in (None, "", valid.replace("cgroup2", "tmpfs"), valid + "\n" + valid,
                       valid + f"\n11 10 0:33 / {self.parent} rw - tmpfs none rw"):
            self.mounts = mounts
            self.assertTrue(perf.probe(self.parent)["obstacles"])

    def test_nested_limit_stops_every_driver_before_launch(self):
        from benchmarks import section_c

        (self.parent.parent / "cpu.max").write_text("300000 100000")
        expected = perf.probe(self.parent)
        self.assertEqual(expected["obstacles"], ["CPU quota below four cores or unavailable at /tests"])
        with patch.object(section_c.cold, "delegation", side_effect=AssertionError("started")):
            for name in ["series", *(job.name for job in perf.PLAN)]:
                with self.subTest(name=name), TemporaryDirectory() as temp:
                    output = Path(temp) / "run"
                    with self.assertRaisesRegex(ValueError, "Unqualified machine"):
                        if name == "series":
                            section_c.run(self.root, self.parent, output)
                        else:
                            section_c.dispatch(name, self.root, self.parent, output)
                    self.assertEqual(list(output.iterdir()), [output / "probe.json"])
                    self.assertEqual(section_c.read(output / "probe.json"), expected)
