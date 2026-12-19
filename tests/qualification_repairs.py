"""A02. Author-selected repairs through the Linux production writer."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import time
from tempfile import TemporaryDirectory
import unittest

from tests import qualification_service as service
from tests.qualification_modules import BINARY, MANIFEST, snapshot, unique
from tests.qualification_service import (
    BAD_REVISION, BOUND, FIX, HOLE, MISTAKE, ROOT, SELECT, digest, encode, execute, frame,
)


def arguments(path, source, replacement=FIX, *extra, selector="s1"):
    return ["apply", path, "strict_bound", selector, replacement, "--revision",
            digest(source), "--json", *extra]


class RepairTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.path = self.root / "Main.lath"
        self.path.write_bytes(MISTAKE.encode())
        self.path.chmod(0o640)
        self.oracle = service.ServiceTests()

    def response(self, process, status):
        self.assertEqual((process.returncode, process.stderr), (status, b""), process.stdout[:500])
        reply = json.loads(process.stdout, object_pairs_hook=unique)
        self.oracle.envelope(reply)
        self.assertEqual((reply["id"], reply["command"], reply["exitCode"]), (None, "apply", status))
        return reply

    def refuse(self, args, status, code=None):
        before = snapshot(self.root)
        reply = self.response(execute(args), status)
        self.assertEqual(snapshot(self.root), before, args)
        self.assertTrue(reply["diagnostics"])
        if code:
            self.assertIn(code, [d["code"] for d in reply["diagnostics"]])
        if status == 1:
            report = reply["result"]
            self.assertIs(report["verified"], False)
            self.assertIs(report["applied"], False)
            self.assertTrue(report["after"]["diagnostics"])
        else:
            self.assertIsNone(reply["result"])
        return reply

    def publish(self, old, expected, *args, selector="s1", replacement=FIX, draft=False):
        original = snapshot(self.root)
        self.assertEqual(self.path.read_bytes(), old.encode())
        trial_args = arguments(self.path, old, replacement, *args, selector=selector)
        trial = execute(["try", *trial_args[1:]])
        self.assertEqual(snapshot(self.root), original)
        self.assertEqual(trial.returncode, 0, trial.stdout[:500])
        preview = json.loads(trial.stdout, object_pairs_hook=unique)
        self.oracle.envelope(preview)
        self.assertIs(preview["result"]["applied"], False)
        reply = self.response(execute(trial_args), 0)
        after = snapshot(self.root)
        self.assertEqual(set(original), set(after))
        for path, value in original.items():
            if path not in (self.path, self.root):
                self.assertEqual(after[path], value)
        self.assertEqual(self.path.read_bytes(), expected.encode())
        self.assertEqual(stat.S_IMODE(self.path.stat().st_mode), stat.S_IMODE(original[self.path][1]))
        self.assertEqual(reply["snapshot"], preview["snapshot"])
        self.assertEqual(reply["revisions"], preview["revisions"])
        self.assertEqual(reply["revisions"][self.path.name], digest(old))
        r = reply["result"]
        self.assertIs(r["verified"], not draft)
        self.assertIs(r["applied"], True)
        self.assertEqual(r["source"], expected)
        self.assertEqual((r["revision"], r["newRevision"]), (digest(old), digest(expected)))
        self.assertNotEqual(reply["snapshot"], r["newSnapshot"])
        for field in ("diff", "source", "revision", "state", "axiomDelta", "dependencyDelta",
                      "obligationDelta", "impacted", "verified"):
            self.assertEqual(r[field], preview["result"][field], field)
        diff = r["diff"]
        self.assertEqual(diff["class"], "review")
        first, last = diff["span"]
        self.assertEqual(old.encode()[first:last], diff["before"].encode())
        self.assertEqual(old.encode()[:first] + diff["after"].encode() + old.encode()[last:],
                         expected.encode())
        for field in ("statementPreserved", "definitionsPreserved"):
            self.assertIs(r["after"][field], True)
        self.assertEqual(r["after"]["comparison"]["differences"], [])
        self.assertEqual(r["after"]["baselineRevision"], digest(old))
        # Expansion selects the repaired manuscript in the same locked snapshot.
        # Unqualified verify also checks its siblings (see test_project).
        query = ["--expand", "strict_bound"] if "--root" in args else []
        replay = execute(["verify", self.path, "--snapshot", r["newSnapshot"], *query, "--json"])
        self.assertEqual(replay.returncode, 1 if draft else 0, replay.stdout[:500])
        observed = json.loads(replay.stdout, object_pairs_hook=unique)
        self.oracle.envelope(observed)
        self.assertEqual(observed["snapshot"], r["newSnapshot"])
        self.assertEqual(observed["revisions"], reply["revisions"] | {self.path.name: digest(expected)})
        self.assertEqual(observed["result"]["state"], r["state"])
        if query:
            self.assertTrue(observed["result"]["lean"]["expansions"]["strict_bound"])
        if not draft:
            for endpoint in ("first", "second"):
                audit = r["after"]["audit"]["inventories"][endpoint]
                self.assertEqual(audit, observed["result"]["audit"]["inventories"][endpoint])
                self.assertIn("strict_bound", audit)
                self.assertTrue(audit["strict_bound"]["dependencies"])
                self.assertIsInstance(audit["strict_bound"]["axioms"], list)
        self.assertEqual(snapshot(self.root), after)
        return r

    def test_transcript(self):
        old = MISTAKE.replace("  calculation\n", "  calc\n")
        fixed = BOUND.replace("  calculation\n", "  calc\n")
        self.assertEqual(digest(old), BAD_REVISION)
        self.path.write_text(old)
        baseline = self.root / "baseline"
        baseline.write_text(old)
        r = self.publish(old, fixed, "--backend", "worker")
        self.assertEqual(r["newRevision"], "69c4b8ed2242b0fa0f7cffef9fd3b6207e58b7a9fe516a8b376f895895cdc89d")
        self.assertEqual((r["diff"]["before"], r["diff"]["after"]), ("a < b  by hab", FIX))
        self.assertIsNone(r["axiomDelta"])
        self.assertIsNone(r["dependencyDelta"])
        compared = execute(["verify", self.path, "--against", baseline, "--json"])
        self.assertEqual(compared.returncode, 0, compared.stdout[:500])
        report = json.loads(compared.stdout, object_pairs_hook=unique)
        self.oracle.envelope(report)
        self.assertEqual(report["result"]["baselineRevision"], BAD_REVISION)
        self.assertIs(report["result"]["statementPreserved"], True)
        self.refuse(arguments(self.path, old), 2, "edit.conflict")
        self.refuse(arguments(self.path, fixed), 2, "edit.unchanged")
        print("A02 historical repair", BAD_REVISION, r["newRevision"])

    def test_draft(self):
        original = HOLE.replace("by hbc", "by ?last").replace("?first", "?first  -- λ").replace("\n", "\r\n")
        fixed = original.replace("?first", "hab")
        self.path.write_bytes(original.encode())
        self.refuse(arguments(self.path, original, selector="?first"), 1, "proof.hole")
        self.refuse(arguments(self.path, original, "a < b  by hab", "--draft", selector="?first"),
                    1, "proof.reason_type_mismatch")
        r = self.publish(original, fixed, "--draft", selector="?first", draft=True)
        self.assertIs(r["stepAudit"]["verified"], True)
        self.oracle.checked(r["stepAudit"]["report"])
        self.assertEqual(r["state"], "incomplete")
        self.assertEqual(r["after"]["obligations"], [r["before"]["obligations"][1]])
        self.assertEqual(r["obligationDelta"], {"added": [], "removed": [r["before"]["obligations"][0]]})
        self.assertEqual(r["stepAudit"]["revision"], digest(fixed))
        self.assertIs(r["after"]["verified"], False)

    def test_byte_preservation(self):
        source = ("-- λ ≤ π\n" + BOUND.replace("by hab", "by hab   -- ∀ λ"))
        source = source.replace("\n", "\r\n")
        self.path.write_bytes(source.encode())
        revised = source.replace(FIX, "a ≤ b by hab")
        r = self.publish(source, revised, replacement="a ≤ b by hab")
        for key in ("axiomDelta", "dependencyDelta"):
            self.assertEqual(r[key], {"strict_bound": {"added": [], "removed": []}})
        for field in ("first", "second"):
            self.assertEqual(r["before"]["audit"]["inventories"][field],
                             r["after"]["audit"]["inventories"][field])

    def test_rejections(self):
        original = arguments(self.path, MISTAKE)
        self.refuse(original[:5] + ["--json"], 2, "invalid_params")
        self.refuse(original + ["--revision", digest(MISTAKE)], 2, "invalid_params")
        self.refuse(original + ["--snapshot", "0" * 64], 2, "edit.conflict")
        self.refuse(original + ["--against", self.path], 2, "invalid_params")
        self.refuse(arguments(self.path, BOUND), 2, "edit.conflict")
        for text in ("show a ≤ c", "assume very_strong : a < c", "define one : ℕ = 1",
                     FIX + "\nend\naxiom invented", FIX + "\rend", FIX + " -- hide",
                     FIX + "\u2028end", FIX + "\u2029show False"):
            self.refuse(arguments(self.path, MISTAKE, text), 2, "edit.unsafe")
        self.refuse(arguments(self.path, MISTAKE, "a ≤ b  by hbc"), 1,
                    "proof.reason_type_mismatch")
        self.refuse(arguments(self.path, MISTAKE, "a ≤ b  by ?new"), 1, "proof.hole")
        for modified in (MISTAKE.replace("a < c", "a ≤ c"),
                         MISTAKE.replace("b < c", "b ≤ c"),
                         MISTAKE.replace("a, b, c", "a, b, c, extra"),
                         "define one : ℕ = 2\n" + MISTAKE):
            self.path.write_text(modified)
            self.refuse(original, 2, "edit.conflict")
        self.path.write_text(MISTAKE)
        request = frame("apply", {**SELECT, "source": MISTAKE, "unit": self.path.name,
                                  "replacement": FIX, "revision": digest(MISTAKE)})
        before = snapshot(self.root)
        for client in ("serve", "agent", "editor"):
            p = execute([client], encode(request).encode())
            self.assertEqual((p.returncode, p.stderr), (0, b""))
            reply = json.loads(p.stdout, object_pairs_hook=unique)
            self.assertEqual(reply["exitCode"], 2)
            self.assertEqual(reply["error"]["code"], "method_not_found")
        self.assertEqual(snapshot(self.root), before)
        print("A02 rejected unapproved, injected, stale, failing, and remote edits")

    def test_project(self):
        (self.root / "lath.toml").write_text(MANIFEST)
        sibling = self.root / "Support.lath"
        sibling.write_text("define one : ℕ = 1\n")

        def capture():
            inspect = execute(["inspect", self.path, *SELECT.values(), "--json"])
            self.assertEqual(inspect.returncode, 0, inspect.stdout[:500])
            return json.loads(inspect.stdout, object_pairs_hook=unique)["snapshot"]

        lock = execute(["build", self.root, "--lock"])
        self.assertEqual(lock.returncode, 0, lock.stdout[:500])
        token = capture()
        self.refuse(arguments(self.path, MISTAKE), 2, "invalid_params")
        args = arguments(self.path, MISTAKE, FIX, "--snapshot", token)
        sibling.write_text("define one : ℕ = 2\n")
        self.refuse(args, 2, "edit.conflict")
        for name, error in (("Main", "edit.unsupported"), ("Missing", "module.missing")):
            sibling.write_text(f"import {name}\ndefine one : ℕ = 2\n")
            self.refuse(arguments(self.path, MISTAKE, FIX, "--snapshot", capture()), 2, error)
        sibling.write_text("define one : ℕ = 2\n")
        current = capture()
        self.assertNotEqual(token, current)
        edit = self.publish(MISTAKE, BOUND, "--root", self.root, "--snapshot", current)
        before = snapshot(self.root)
        replay = execute(["verify", self.path, "--snapshot", edit["newSnapshot"], "--json"])
        self.assertEqual(snapshot(self.root), before)
        self.assertEqual((replay.returncode, replay.stderr), (0, b""), replay.stdout[:500])
        observed = json.loads(replay.stdout, object_pairs_hook=unique)
        self.assertEqual(set(observed), service.KEYS)
        self.assertEqual((observed["version"], observed["id"], observed["command"],
                          observed["exitCode"], observed["error"]), (2, None, "verify", 0, None))
        self.assertEqual(observed["diagnostics"], [])
        self.assertIsNone(observed["identityReason"])
        self.assertEqual(observed["snapshot"], edit["newSnapshot"])
        revisions = {"Main.lath": digest(BOUND), "Support.lath": digest("define one : ℕ = 2\n")}
        self.assertEqual(observed["revisions"], revisions)
        result = observed["result"]
        self.assertEqual(result["revision"], edit["newRevision"])
        self.assertIs(result["verified"], True)
        self.assertEqual(result["state"], "passed")
        keys = ["Study.Main.strict_bound", "Study.Support.one"]
        self.assertEqual(set(result["summary"]), {"compilation", "verification", "axioms", "obligations"})
        for stage in result["summary"].values():
            self.assertIs(stage["passed"], True)
            self.assertEqual((stage["exitCode"], stage["count"]), (0, len(keys)))
            self.assertEqual([row["id"] for row in stage["declarations"]], keys)
        claims = result["assessment"]["claims"]
        self.assertEqual(set(claims), set(keys))
        for key, path in zip(keys, revisions, strict=True):
            claim = claims[key]
            self.assertEqual((claim["id"], claim["path"], claim["revision"]), (key, path, revisions[path]))
            self.assertEqual(claim["state"], "verified")
            self.assertIs(claim["verified"], True)
            self.oracle.checked(claim["proof"])
        projected = claims[keys[0]]["proof"]
        self.assertEqual(projected["emission"]["names"], ["LathPaper0XDecl0"])
        for endpoint in ("first", "second"):
            audit = edit["after"]["audit"]["inventories"][endpoint]["strict_bound"]
            self.assertEqual(projected["audit"]["inventories"][endpoint], {"LathPaper0XDecl0": audit})
        self.path.write_text(MISTAKE)
        (self.root / "lath.lock").write_bytes(b"{}\n")
        self.refuse(arguments(self.path, MISTAKE, FIX, "--snapshot", current), 2)
        print("A02 stale sibling and broken lock refused", token, current)

    def test_aliases(self):
        alias = self.root / "Alias.lath"
        alias.symlink_to(self.path)
        self.refuse(arguments(alias, MISTAKE), 2)
        nested = self.root / "dir"
        nested.symlink_to(self.root, target_is_directory=True)
        self.refuse(arguments(nested / self.path.name, MISTAKE), 2)
        self.path.chmod(0o440)
        self.refuse(arguments(self.path, MISTAKE), 2)
        self.path.chmod(0o600)
        other = self.root / "Other.lath"
        os.link(self.path, other)
        self.refuse(arguments(other, MISTAKE), 2)
        self.refuse(arguments(self.path, MISTAKE), 2)

    def test_writers(self):
        options = [FIX, "a ≤ b by hab"]
        competing = [arguments(self.path, MISTAKE, replacement) for replacement in options]
        with ThreadPoolExecutor(max_workers=2) as pool:
            attempts = list(pool.map(execute, competing))
        self.assertCountEqual([p.returncode for p in attempts], [0, 2],
                              [p.stdout[:350] for p in attempts])
        for attempt, replacement in zip(attempts, options, strict=True):
            r = self.response(attempt, attempt.returncode)
            if attempt.returncode:
                self.assertEqual(r["error"]["code"], "edit.conflict")
            else:
                actual = MISTAKE.replace("a < b  by hab", replacement)
                self.assertEqual(self.path.read_bytes(), actual.encode())
                self.assertEqual(r["result"]["newRevision"], digest(actual))
        self.assertEqual(list(self.root.iterdir()), [self.path])
        print("A02 two writers, one publication")

    def test_cancellation(self):
        before = snapshot(self.root)
        with subprocess.Popen([BINARY, *arguments(self.path, MISTAKE)], cwd=ROOT, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            # Wait until the handler is armed and the verifier has a child.
            # No sleeps determine whether an edit is safe to publish.
            deadline = time.monotonic() + 90
            while child.poll() is None and time.monotonic() < deadline:
                children = subprocess.run(["ps", "--ppid", str(child.pid), "-o", "comm="],
                                          capture_output=True, timeout=10)
                if b"lean" in children.stdout.split():
                    child.send_signal(signal.SIGINT)
                    break
                time.sleep(0.05)
            stdout, stderr = child.communicate(timeout=180)
        cancelled = self.response(subprocess.CompletedProcess(child.args, child.returncode, stdout, stderr), 3)
        self.assertEqual(cancelled["error"]["code"], "edit.cancelled")
        self.assertEqual(snapshot(self.root), before)
        print("A02 cancelled with verifier active")

    def test_rust_controls(self):
        expected = {"packages::repair::tests::" + name for name in (
            "preserves_bytes_and_mode", "rejects_stale_identity_and_aliases",
            "serializes_concurrent_writers", "rechecks_project_dependencies",
            "rolls_back_on_failure_or_revocation")}
        expected.update("service::repair::tests::" + name for name in (
            "explicit_revision_and_read_only_streams", "cancellation_precedes_file_access",
            "preserves_unrelated_bytes", "verified_trial_is_bound_to_its_evidence"))
        result = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--lib", "--release", "--features",
             "qualification", "--", "service::repair::tests::", "packages::repair::tests::",
             "--test-threads=1", "--show-output"],
            cwd=ROOT, capture_output=True, text=True, timeout=900)
        self.assertEqual(result.returncode, 0, result.stderr[-1000:] + result.stdout[-2000:])
        names = re.findall(r"^test (\S+) \.\.\. ok$", result.stdout, re.MULTILINE)
        self.assertCountEqual(names, expected)
        self.assertIn(f"{len(expected)} passed; 0 failed; 0 ignored;", result.stdout)
        print("A02 storage and evidence controls", *names)
