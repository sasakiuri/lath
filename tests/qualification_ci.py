"""U04. Exercise the release command surface and each CI boundary offline."""

import json
from pathlib import Path
import re
import signal
import subprocess
from tempfile import TemporaryDirectory
import time
import unittest

from tests import qualification_toolchain
from tests.qualification_modules import BINARY, MANIFEST, snapshot, unique
from tests.qualification_packages import diamond
from tests.qualification_service import ROOT, digest, encode, execute, frame
from tests.qualification_toolchain import CLEAN, OPEN, STAGES


class ToolchainTests(qualification_toolchain.ToolchainTests):
    """Expose each command group separately to the qualified runner."""


def decode(data):
    return json.loads(data, object_pairs_hook=unique)


class CiTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.main = self.root / "Main.lath"
        self.main.write_text(CLEAN)

    def lock(self):
        proc = execute(["build", self.root, "--lock"])
        self.assertEqual((proc.returncode, proc.stderr), (0, b""), proc.stdout[:500])

    def report(self, reply, status):
        self.assertEqual((reply["version"], reply["command"], reply["exitCode"]), (2, "ci", status))
        self.assertIsNone(reply["error"])
        result = reply["result"]
        self.assertIs(result["verified"], False)
        self.assertEqual(result["state"], ("passed", "failed", "invalid", "unavailable")[status])
        stages = result["stages"]
        self.assertEqual([row["name"] for row in stages], list(STAGES))
        self.assertEqual({row["snapshot"] for row in stages}, {reply["snapshot"]})
        self.assertEqual(max(row["exitCode"] for row in stages), status)
        self.assertEqual(result["exitCode"], status)
        for row in stages:
            self.assertEqual(row["exitCode"] == 0, row["state"] == "passed")
            if row["state"] == "passed":
                self.assertTrue(row["evidence"])
                self.assertIsInstance(row["evidence"], dict)
                self.assertIsNotNone(reply["snapshot"])
            elif row["state"] == "blocked":
                self.assertIsNone(row["evidence"])
            else:
                self.assertTrue(row["diagnostics"])
        if status:
            self.assertTrue(reply["diagnostics"])
        else:
            self.assertFalse([d for d in reply["diagnostics"] if d["severity"] == "error"])
            self.assertEqual(stages[0]["evidence"]["revisions"], reply["revisions"])
            self.assertEqual(stages[1]["evidence"]["canonical"], stages[0]["evidence"]["modules"])
            declarations = stages[3]["evidence"]["declarations"]
            for i in (3, 4, 6, 7):
                rows = stages[i]["evidence"]["declarations"]
                self.assertEqual([d["id"] for d in rows], [d["id"] for d in declarations])
                self.assertGreater(len(rows), 0)
            for compiled, checked in zip(declarations, stages[4]["evidence"]["declarations"], strict=True):
                self.assertTrue(compiled["compiled"] and checked["verified"] and checked["statementPreserved"])
                self.assertEqual({compiled["codeSha256"], checked["first"], checked["second"]},
                                 {compiled["codeSha256"]})
                self.assertRegex(checked["coreSha256"], "^[0-9a-f]{64}$")
            self.assertTrue(all(d["audited"] for d in stages[6]["evidence"]["declarations"]))
            self.assertTrue(all(d["complete"] and not d["open"]
                                for d in stages[7]["evidence"]["declarations"]))
        print("U04 CI", status, reply["snapshot"], [s["state"] for s in stages],
              [d["code"] for d in reply["diagnostics"]], flush=True)
        return {s["name"]: s for s in stages}

    def cli(self, target, status=0, *args):
        before = snapshot(self.root)
        proc = execute(["ci", target, "--json", *args])
        self.assertEqual(snapshot(self.root), before)
        self.assertEqual((proc.returncode, proc.stderr), (status, b""), proc.stdout[:900])
        self.assertEqual(len(proc.stdout.splitlines()), 1)
        reply = decode(proc.stdout)
        self.report(reply, status)
        return reply

    def transports(self, status, project=False, stale=False):
        flags = ["--root", self.root] if project else []
        params = {"source": self.main.read_text(), "unit": self.main.name}
        if stale:
            params["snapshot"] = "0" * 64
        cli = self.cli(self.main, status, *flags, *(["--snapshot", params["snapshot"]] if stale else []))
        for client in ("editor", "agent"):
            before = snapshot(self.root)
            proc = execute([client, "--protocol", "2", *flags], encode(frame("ci", params)).encode())
            self.assertEqual(snapshot(self.root), before)
            self.assertEqual((proc.returncode, proc.stderr), (0, b""))
            reply = decode(proc.stdout)
            self.report(reply, status)
            self.assertEqual(reply["id"], 42)
            self.assertEqual(dict(reply, id=None), cli)
        return cli

    def test_standalone(self):
        success = self.transports(0)
        self.assertEqual(success["revisions"], {"Main.lath": digest(CLEAN)})
        self.main.write_text(OPEN)
        failure = self.transports(1)
        self.assertNotEqual(success["snapshot"], failure["snapshot"])
        self.assertIn("proof.hole", [d["code"] for d in failure["diagnostics"]])
        self.assertEqual(failure["result"]["stages"][-1]["state"], "failed")
        self.main.write_text(CLEAN.replace("n = n", "n=n"))
        difference = self.cli(self.main, 1)
        self.assertEqual([s["name"] for s in difference["result"]["stages"] if s["exitCode"]],
                         ["formatting"])

    def test_project(self):
        (self.root / "lath.toml").write_text(MANIFEST)
        (self.root / "Base.lath").write_text("define seed : ℕ = 1\n")
        self.main.write_text("import Base\ndefine answer : ℕ = seed + 1\n")
        self.lock()
        passed = self.transports(0, project=True)
        project = self.cli(self.root)
        self.assertEqual(passed["result"]["stages"], project["result"]["stages"])
        self.assertEqual(project["result"]["revision"], project["snapshot"])
        accumulated = project["result"]["stages"][5]["evidence"]
        self.assertEqual([r["id"] for r in accumulated["cases"]], ["Study.Base.seed", "Study.Main.answer"])
        (self.root / "Base.lath").write_text("define seed : ℕ=1\n")
        changed = self.transports(1, project=True)
        self.assertNotEqual(passed["snapshot"], changed["snapshot"])
        self.assertIn(("Base.lath", "format.difference"), [(d["file"], d["code"]) for d in changed["diagnostics"]])
        (self.root / "lath.lock").write_text("{}\n")
        broken = self.transports(2, project=True)
        self.assertIsNone(broken["snapshot"])
        self.assertEqual([s["state"] for s in broken["result"]["stages"]], ["invalid"] + ["blocked"] * 7)

    def test_diamond(self):
        files = diamond()
        files["Main.lath"] = files.pop("Result.lath")
        for local, source in files.items():
            path = self.root / local
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(source if isinstance(source, bytes) else source.encode())
        self.lock()
        result = self.cli(self.root)
        self.assertEqual(len(result["revisions"]), 5)
        deps = result["result"]["stages"][0]["evidence"]
        self.assertEqual(len(deps["modules"]), 4)
        copies = sorted(k for k in result["revisions"] if k.endswith("/Seed.lath"))
        self.assertEqual(len(copies), 2)
        (self.root / copies[1]).write_text("define seed : ℕ = 77\n")
        stale = self.cli(self.root, 2)
        self.assertEqual(stale["result"]["stages"][0]["state"], "invalid")

    def test_named_cases(self):
        (self.root / "lath.toml").write_text(MANIFEST + '\n[test]\ncases = ["cases.json"]\n')
        examples = ROOT / "tests/mathematical"
        for fixture, status in (("pass", 0), ("fail", 1)):
            sample = decode((examples / (fixture + ".json")).read_bytes())["cases"][0]
            (self.root / "cases.json").write_text(json.dumps({"version": 1, "cases": [sample]}))
            self.lock()
            result = self.cli(self.root, status)
            tests = result["result"]["stages"][5]
            self.assertEqual(tests["exitCode"], status)
            self.assertEqual([r["id"] for r in tests["evidence"]["cases"]], [sample["id"]])
            self.assertEqual([s["name"] for s in result["result"]["stages"] if s["exitCode"]],
                             ["tests"] if status else [])

    def test_stale(self):
        conflict = self.transports(2, stale=True)
        self.assertIn("edit.conflict", [d["code"] for d in conflict["diagnostics"]])
        request = frame("ci", {"source": CLEAN, "stages": [{"passed": True}]})
        for version in (1, 2):
            request["version"] = version
            proc = execute(["serve", "--protocol", str(version)], encode(request).encode())
            self.assertEqual(proc.returncode, 0)
            self.assertEqual(decode(proc.stdout)["error"]["code"],
                             "method_not_found" if version == 1 else "invalid_params")

    def test_cancellation(self):
        before = snapshot(self.root)
        with subprocess.Popen([BINARY, "ci", self.main, "--json"], cwd=ROOT, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            deadline = time.monotonic() + 90
            sent = False
            while child.poll() is None and time.monotonic() < deadline:
                active = subprocess.run(["ps", "--ppid", str(child.pid), "-o", "comm="],
                                        capture_output=True, timeout=10)
                if b"lean" in active.stdout.split():
                    child.send_signal(signal.SIGINT)
                    sent = True
                    break
                time.sleep(0.05)
            stdout, stderr = child.communicate(timeout=180)
        self.assertTrue(sent)
        self.assertEqual(snapshot(self.root), before)
        self.assertEqual((child.returncode, stderr), (3, b""))
        reply = decode(stdout)
        self.report(reply, 3)
        self.assertEqual([d["code"] for d in reply["diagnostics"]], ["ci.cancelled"])

    def test_stage_controls(self):
        name = "service::ci::tests::every_stage_is_mandatory"
        proc = subprocess.run(["cargo", "test", "--locked", "--offline", "--lib", "--release",
                               "--features", "qualification", "--", name, "--exact", "--show-output"],
                              cwd=ROOT, capture_output=True, text=True, timeout=900)
        self.assertEqual(proc.returncode, 0, proc.stderr[-1000:] + proc.stdout[-1000:])
        self.assertEqual(re.findall(r"^test (\S+) \.\.\. ok$", proc.stdout, re.MULTILINE), [name])
        self.assertIn("1 passed; 0 failed; 0 ignored;", proc.stdout)
        self.assertEqual(re.findall(r"^CI (\w+) rejected ", proc.stdout, re.MULTILINE), list(STAGES))
        print("U04 live stage mutations rejected", *STAGES)
