"""U04 command transcripts. All inputs are fixed public examples or authored controls."""

from hashlib import sha256
import io
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest

from lath.mir import syntax_expr
from lath.terms import expr
from tests import qualification_editor as editor
from tests import qualification_repairs as repairs
from tests import qualification_service as service
from tests import rust_differential as legacy
from tests.qualification_explicit import check_inventory, compare_declaration
from tests.qualification_modules import BINARY, MANIFEST, snapshot, unique
from tests.qualification_service import BOUND, FIX, HOLE, ROOT, digest, encode, frame


# One owner per P0 command. Check both the inventory against the published
# table and the actual process outcomes against the inventory.
COMMANDS = {
    "test_setup": ("init", "build", "doctor"),
    "test_manuscript": ("check", "verify", "audit", "ir", "format", "lint", "test"),
    "test_steps": ("inspect", "search", "prove", "explain", "try", "apply"),
    "test_conversions": ("import", "export", "roundtrip"),
    "test_article": ("doc",),
    "test_streams": ("serve", "lsp"),
    "test_commands": ("ci",),
}
STAGES = ("dependencies", "formatting", "lint", "compilation", "verification",
          "tests", "axioms", "obligations")
CLEAN = "lemma selfEqual\n  let n ∈ ℕ\n  show n = n\nproof\n  by reflexivity\nend\n"
OPEN = CLEAN.replace("reflexivity", "?gap")
ID = "selfEqual"


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)


def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()


class ToolchainTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.main = self.root / "Main.lath"
        self.calls = set()

    def tearDown(self):
        if self._testMethodName in COMMANDS:
            required = {(command, success) for command in COMMANDS[self._testMethodName]
                        for success in (True, False)}
            self.assertEqual(self.calls, required)

    def execute(self, command, *args, status=0, data=b"", writes=()):
        before = snapshot(self.root)
        proc = subprocess.run([BINARY, command, *args], input=data, capture_output=True,
                              cwd=ROOT, timeout=1200)
        after = snapshot(self.root)
        # Only the named output and its immediate directory may change.
        allowed = {*writes, *(p.parent for p in writes)}
        for path in (before.keys() | after.keys()) - allowed:
            self.assertEqual(before.get(path), after.get(path), (command, path))
        self.assertEqual((proc.returncode, proc.stderr), (status, b""), (args, proc.stdout[:800]))
        return proc.stdout

    def envelope(self, reply, command, status, ident=None):
        self.assertEqual(set(reply), service.KEYS)
        self.assertIs(type(reply["version"]), int)
        self.assertIs(type(reply["exitCode"]), int)
        self.assertEqual((reply["version"], reply["command"], reply["id"], reply["exitCode"]),
                         (2, command, ident, status))
        self.assertNotEqual(reply["result"] is None, reply["error"] is None)
        if reply["snapshot"] is None:
            self.assertIsNone(reply["revisions"])
            self.assertTrue(reply["identityReason"])
        else:
            self.assertIsNone(reply["identityReason"])
            self.assertRegex(reply["snapshot"], "^[a-f0-9]{64}$")
            self.assertTrue(reply["revisions"])
            for revision in reply["revisions"].values():
                self.assertRegex(revision, "^[a-f0-9]{64}$")
        diagnostics = reply["diagnostics"]
        self.assertIsInstance(diagnostics, list)
        order = []
        for row in diagnostics:
            for field in ("category", "code", "message", "severity"):
                self.assertTrue(row[field])
            for field in ("related", "suggestions"):
                self.assertIsInstance(row[field], list)
            if row["span"] is not None:
                a, b = row["span"]
                self.assertTrue(0 <= a <= b)
            order.append((row["file"] or "", row["span"] or [], row["code"]))
        self.assertEqual(order, sorted(order))
        if status:
            self.assertTrue(diagnostics)
            self.assertIsNot((reply["result"] or {}).get("verified"), True)
        else:
            self.assertIsNone(reply["error"])
            self.assertIsInstance(reply["result"], dict)
        return [d["code"] for d in diagnostics]

    def cli(self, command, *args, status=0, issue=None, writes=()):
        raw = self.execute(command, *args, "--json", status=status, writes=writes)
        self.assertEqual(len(raw.splitlines()), 1)
        reply = json.loads(raw.decode(), object_pairs_hook=unique)
        codes = self.envelope(reply, command, status)
        if issue:
            self.assertIn(issue, codes)
        self.calls.add((command, status == 0))
        print("U04", command, status, reply["snapshot"], *codes, flush=True)
        return reply

    def checked(self, proof, names):
        service.ServiceTests.checked(self, proof)
        self.assertEqual(proof["emission"]["names"], names)
        endpoints = []
        for stage in ("first", "second"):
            exchange = proof[stage]
            request = exchange["request"]["params"]
            self.assertEqual(request["names"], names)
            self.assertEqual(request["code"], proof["emission"]["code"])
            result = exchange["result"]
            self.assertEqual([r["name"] for r in result["declarations"]], names)
            self.assertEqual(result["unapproved"], dict.fromkeys(names, []))
            check_inventory(self, result, proof["audit"]["inventories"][stage])
            endpoints.append(digest(canonical({k: v for k, v in result.items() if k != "timingsNs"})))
        self.assertEqual(*endpoints)
        return endpoints[0]

    def test_setup(self):
        # Unknown commands must return immediately even if a caller leaves
        # stdin open for an interactive service.
        with subprocess.Popen([BINARY, "unknown", "--json"], cwd=ROOT, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                self.assertEqual(proc.wait(timeout=10), 2)
                self.assertEqual(proc.stderr.read(), b"")
                failed = json.loads(proc.stdout.read(), object_pairs_hook=unique)
            finally:
                if proc.poll() is None:
                    proc.kill()
        self.assertEqual(self.envelope(failed, "unknown", 2), ["invalid_params"])
        manifest, lock = self.root / "lath.toml", self.root / "lath.lock"
        initial = self.cli("init", self.root, "--name", "Study", writes=(manifest, lock))
        self.assertEqual(set(self.root.iterdir()), {manifest, lock})
        result = initial["result"]
        self.assertEqual(result["paths"], ["lath.toml", "lath.lock"])
        self.assertEqual(initial["revisions"], {p.name: hash_file(p) for p in (manifest, lock)})
        self.assertEqual(result["manifestSha256"], hash_file(manifest))
        self.assertEqual(result["lockSha256"], hash_file(lock))
        self.assertEqual(lock.read_text(), canonical(result["lock"]) + "\n")
        self.assertEqual(result["lock"]["root"]["name"], "Study")
        self.assertIs(result["verified"], False)
        self.cli("init", self.root, status=2, issue="project.exists")

        self.main.write_text(CLEAN)
        reply = self.cli("build", self.root)
        result = reply["result"]
        self.assertEqual(reply["revisions"], {"Main.lath": digest(CLEAN)})
        self.assertEqual(result["order"], ["Study.Main"])
        module, = result["modules"]
        self.assertEqual(module["revision"], digest(CLEAN))
        self.assertEqual(module["exports"], ["Study.Main.selfEqual"])
        self.assertEqual(result["artifacts"], [{"module": "Study.Main", "sha256": digest(canonical(module))}])
        self.assertEqual(result["proofState"], "unchecked")
        self.assertIs(result["verified"], False)
        self.assertEqual(result["lockSha256"], hash_file(lock))
        legacy_build = json.loads(self.execute("build", self.root), object_pairs_hook=unique)
        self.assertEqual(legacy_build, {k: v for k, v in result.items() if k not in ("revision", "diagnostics")})

        doctor = self.cli("doctor", self.root)
        report = doctor["result"]
        self.assertIs(report["verified"], False)
        self.assertEqual(report["state"], "ready")
        self.assertEqual(report["platform"], "linux-x86_64-gnu")
        self.assertEqual(report["project"]["lockSha256"], hash_file(lock))
        self.assertEqual(report["revision"], doctor["snapshot"])
        self.assertEqual(doctor["revisions"], reply["revisions"])
        self.assertEqual(report["environment"], result["lock"]["environment"])
        self.assertEqual(report["environmentSha256"], digest(canonical(report["environment"])))
        self.assertEqual(report["backend"]["leanVersion"], (ROOT / "lean-toolchain").read_text().strip().split(":v")[1])
        self.assertEqual(report["backend"]["trustLevel"], 0)
        self.assertIn("verify", report["backend"]["methods"])
        detached = self.cli("doctor")
        self.assertIsNone(detached["snapshot"])
        self.assertIsNone(detached["result"]["project"])
        self.assertEqual(detached["result"]["revision"], report["environmentSha256"])
        manifest.write_text(manifest.read_text() + "# changed after locking\n")
        for command in ("build", "doctor"):
            self.cli(command, self.root, status=2, issue="package.lock_mismatch")

    def test_commands(self):
        table = (ROOT / "docs/specification/toolchain.md").read_text().split("| P0 command", 1)[1]
        documented = re.findall(r"^\| `([a-z]+)`", table.split("\n\n", 1)[0], re.MULTILINE)
        commands = [name for group in COMMANDS.values() for name in group]
        self.assertEqual(len(commands), 23)
        self.assertEqual(len(set(commands)), 23)
        self.assertCountEqual(commands, documented)
        self.main.write_text(CLEAN)
        accepted = self.cli("ci", self.main)
        self.main.write_text(OPEN)
        denied = self.cli("ci", self.main, status=1, issue="proof.hole")
        self.assertNotEqual(accepted["snapshot"], denied["snapshot"])
        for reply, source, expected in ((accepted, CLEAN, "passed"), (denied, OPEN, "failed")):
            self.assertEqual(reply["revisions"], {self.main.name: digest(source)})
            report = reply["result"]
            self.assertEqual(report["state"], expected)
            self.assertIs(report["verified"], False)
            stages = report["stages"]
            self.assertEqual([r["name"] for r in stages], list(STAGES))
            self.assertEqual({r["snapshot"] for r in stages}, {reply["snapshot"]})
            self.assertEqual(report["exitCode"], reply["exitCode"])
            if expected == "passed":
                for stage in stages:
                    self.assertEqual((stage["state"], stage["exitCode"]), ("passed", 0))
                    self.assertTrue(stage["evidence"])
            else:
                self.assertNotEqual(stages[-1]["state"], "passed")

    def test_manuscript(self):
        self.main.write_text(CLEAN)
        revisions = {self.main.name: digest(CLEAN)}
        identities = set()
        for command in ("ir", "check", "audit", "verify", "test", "format", "lint"):
            args = ["--check"] if command == "format" else []
            row = self.cli(command, self.main, *args)
            self.assertEqual(row["revisions"], revisions)
            self.assertEqual(row["diagnostics"], [])
            identities.add(row["snapshot"])
            result = row["result"]
            self.assertIs(result["verified"], command == "verify")
            if command == "ir":
                graph = result["mir"]
                self.assertEqual((graph["format"], graph["version"]), ("lath.mir", 2))
                self.assertEqual(graph["revision"], digest(CLEAN))
                self.assertEqual("".join(t["text"] for t in graph["tokens"]), CLEAN)
                self.assertEqual([n["name"] for n in graph["nodes"] if n["kind"] == "declaration"], [ID])
                goal, = result["obligations"]
                self.assertEqual(goal["goal"][:2], ["=", "Prop"])
            elif command in ("check", "audit"):
                self.assertEqual(result["state"], "passed")
                report = result["assessment"]
                self.assertEqual(report["snapshot"], row["snapshot"])
                stage = result["summary"]["compilation" if command == "check" else "axioms"]
                self.assertIs(stage["passed"], True)
                self.assertEqual([d["id"] for d in stage["declarations"]], [ID])
                if command == "audit":
                    self.assertIs(result["summary"]["obligations"]["passed"], True)
                    reference = self.checked(report["document"], [ID])
            elif command == "verify":
                self.assertEqual(self.checked(result, [ID]), reference)
            elif command == "test":
                case, = result["cases"]
                self.assertEqual((case["id"], case["class"], case["status"]), (ID, "proof", "passed"))
                self.assertIs(case["passed"], True)
                self.assertIs(case["verified"], False)
                self.assertEqual(self.checked(result["document"], [ID]), reference)
            elif command == "format":
                self.assertEqual(result["text"], CLEAN)
                self.assertIs(result["changed"], False)
                proof, = result["evidence"]["proofs"]
                self.assertEqual((proof["before"], proof["after"]), (reference, reference))
            elif command == "lint":
                self.assertEqual(self.checked(result["check"], [ID]), reference)
        self.assertEqual(len(identities), 1)

        self.main.write_text(OPEN)
        for command in ("check", "lint", "verify", "test"):
            issue = "test.failed" if command == "test" else "proof.hole"
            row = self.cli(command, self.main, status=1, issue=issue)
            if command == "test":
                document = row["result"]["document"]
                self.assertIn("proof.hole", [r["code"] for r in document["diagnostics"]])
                self.assertIs(document["verified"], False)
            self.assertEqual(row["revisions"], {self.main.name: digest(OPEN)})
            self.assertNotIn(row["snapshot"], identities)
        self.main.write_text("axiom unpaid\n  show ∀ n : ℕ, n = n\nend\n")
        self.cli("audit", self.main, status=1, issue="axiom.unapproved")
        self.main.write_text(CLEAN.replace("  show", "show"))
        self.cli("format", self.main, "--check", status=1, issue="format.difference")
        self.main.write_text("theorem broken\nshow")
        self.cli("ir", self.main, status=2, issue="syntax.unsupported")

        self.main.write_text(CLEAN)
        self.lock()
        reply = self.cli("verify", self.root)
        self.assertEqual(reply["revisions"], revisions)
        self.assertNotIn(reply["snapshot"], identities)
        report = reply["result"]
        self.assertIs(report["verified"], True)
        self.assertEqual(report["state"], "passed")
        self.assertIsNone(report["assessment"]["document"])
        key = "Study.Main.selfEqual"
        self.assertEqual(set(report["assessment"]["claims"]), {key})
        claim = report["assessment"]["claims"][key]
        self.assertEqual((claim["id"], claim["state"]), (key, "verified"))
        self.checked(claim["proof"], ["LathPaper0XDecl0"])
        summary = report["summary"]
        self.assertEqual(set(summary), {"compilation", "verification", "axioms", "obligations"})
        for part in summary.values():
            self.assertIs(part["passed"], True)
            self.assertEqual([item["id"] for item in part["declarations"]], [key])
        self.assertEqual(summary["axioms"]["declarations"][0]["axioms"], [])

        # A locally admitted spelling is not a verified proof of this false equality.
        self.main.write_text(CLEAN.replace("reflexivity", "Lean rfl").replace("n = n", "n = n + 1"))
        failed = self.cli("verify", self.root, status=1)["result"]
        self.assertIs(failed["summary"]["compilation"]["passed"], True)
        self.assertIs(failed["summary"]["verification"]["passed"], False)
        self.assertIs(failed["verified"], False)

    def lock(self):
        (self.root / "lath.toml").write_text(MANIFEST)
        raw = self.execute("build", self.root, "--lock", writes=(self.root / "lath.lock",))
        linked = json.loads(raw, object_pairs_hook=unique)
        self.assertEqual(linked["lockSha256"], hash_file(self.root / "lath.lock"))
        self.assertIs(linked["verified"], False)
        return linked

    def test_steps(self):
        self.main.write_text(HOLE)
        declaration = "strict_bound"
        responses = {}
        for command, selector in (("inspect", "line:8"), ("search", "?first"), ("explain", "s1")):
            row = self.cli(command, self.main, declaration, selector, issue="proof.hole")
            result = row["result"]
            self.assertIs(result["verified"], False)
            self.assertEqual((result["declaration"], result["step"], result["line"]), (declaration, "s1", 8))
            self.assertEqual(result["goal"], "a ≤ b")
            self.assertEqual(result["variables"], dict.fromkeys("abc", "ℝ"))
            self.assertEqual(result["assumptions"], {"hab": "a ≤ b", "hbc": "b < c"})
            start, end = result["origin"]
            self.assertEqual(HOLE.encode()[start:end], b"?first")
            self.assertEqual(result["revision"], digest(HOLE))
            responses[command] = row
            self.cli(command, self.main, declaration, "s9", status=2, issue="step.missing")
        self.assertEqual(len({reply["snapshot"] for reply in responses.values()}), 1)
        visible = responses["inspect"]["result"]
        for reply in responses.values():
            for field in ("typedGoal", "premises", "stepId", "reasonId", "origin"):
                self.assertEqual(reply["result"][field], visible[field])
        entry = responses["explain"]["result"]["derivation"]["completion"]["entries"][0]
        self.assertEqual(entry["residual"], visible["typedGoal"])
        self.assertEqual(entry["step"], visible["stepId"])
        search = responses["search"]["result"]
        candidate = search["candidates"][0]
        self.assertEqual((candidate["rank"], candidate["reference"]), (1, "hab"))
        self.assertIs(candidate["verified"], False)
        self.assertEqual((candidate["missing"], candidate["remaining"]), ([], []))
        self.assertEqual(search["premises"][candidate["id"]], visible["typedGoal"])

        target = (self.main, declaration, "s1")
        limited = self.cli("prove", *target, "--budget", "0", status=1, issue="proof.search_limit")
        self.assertIsNone(limited["result"]["candidate"])
        self.assertIsNone(limited["result"]["replacement"])
        proof = self.cli("prove", *target)
        self.assertEqual(proof["snapshot"], responses["search"]["snapshot"])
        report = proof["result"]
        self.assertEqual(report["candidate"], candidate)
        self.assertEqual(report["replacement"], "Lean hab")
        self.assertEqual(report["source"], HOLE.replace("?first", "Lean hab"))
        self.assertEqual(report["diff"], {"class": "review", "before": "?first", "after": "Lean hab",
                                          "span": visible["origin"]})
        self.assertIs(report["applied"], False)
        self.assertIs(report["verified"], True)
        self.assertEqual(report["before"]["state"], "incomplete")
        self.assertEqual(report["after"]["revision"], digest(report["source"]))
        proof_digest = self.checked(report["after"], [declaration])

        # The named manual repair should use exactly the same premise.
        revision = ("--revision", digest(HOLE))
        denied = self.cli("try", *target, "a < b  by hab", *revision, status=1,
                          issue="proof.reason_type_mismatch")
        self.assertIs(denied["result"]["applied"], False)
        trial = self.cli("try", *target, FIX, *revision)
        applied = self.cli("apply", *target, FIX, *revision, writes=(self.main,))
        self.assertEqual(self.main.read_bytes(), BOUND.encode())
        for row, changed in ((trial, False), (applied, True)):
            self.assertEqual(row["snapshot"], proof["snapshot"])
            self.assertEqual(row["revisions"], {self.main.name: digest(HOLE)})
            result = row["result"]
            self.assertIs(result["applied"], changed)
            self.assertIs(result["verified"], True)
            self.assertEqual(result["revision"], digest(HOLE))
            self.assertEqual(result["source"], BOUND)
            self.assertEqual(result["before"]["state"], "incomplete")
            self.assertEqual(result["after"]["revision"], digest(BOUND))
            self.assertIs(result["after"]["statementPreserved"], True)
            self.assertEqual(self.checked(result["after"], [declaration]), proof_digest)
        self.assertEqual(applied["result"]["newRevision"], digest(BOUND))
        self.assertNotEqual(applied["result"]["newSnapshot"], proof["snapshot"])
        stale = self.cli("apply", *target, FIX, *revision, status=2, issue="edit.conflict")
        self.assertEqual(stale["snapshot"], applied["result"]["newSnapshot"])

    def converted(self, report, language, source, name):
        self.assertIs(report["verified"], True)
        self.assertIs(report["converted"], True)
        self.assertIs(report["dependsOnRetainedSource"], False)
        self.assertEqual((report["status"], report["class"]), ("converted", "natural"))
        self.assertEqual((report["language"], report["source"]), (language, source))
        self.assertEqual(report["revision"], digest(source))
        self.assertEqual(report["diagnostics"], [])
        self.assertEqual(report["fidelity"]["proofStructure"], "checked")
        self.assertIs(report["fidelity"]["naturalWording"], True)
        self.assertEqual(report["fidelity"]["bytes"], "archived")
        self.assertEqual(report["fidelity"]["comments"], "archived")
        imported = report["original"] if language == "lean" else report["import"]
        self.assertIs(imported["submitted"], True)
        self.assertEqual(imported["status"], "imported")
        self.assertEqual(imported["revision"], digest(imported["source"]))
        self.assertEqual(imported["source"], (report.get("presentation") or {}).get("code", report["lean"]))
        original = imported["evidence"]["result"]
        self.assertEqual(original["status"], "accepted")
        self.assertEqual(original["unapproved"], {name: []})
        inventory = report["lowLevel"]["inventories"]
        check_inventory(self, original, inventory)
        declaration, = original["declarations"]
        self.assertEqual(declaration["name"], name)
        checks = [(report["replay"], report["reconstructed"])]
        if language == "lean":
            self.assertEqual(imported["source"], source)
            self.assertEqual(report["reconstructed"], report["lath"])
        else:
            checks.append((report["original"], source))
            self.assertEqual(report["original"]["emission"]["code"], report["lean"])
        for proof, manuscript in checks:
            self.assertEqual(proof["revision"], digest(manuscript))
            self.checked(proof, [name])
            for stage in ("first", "second"):
                self.assertEqual(proof["audit"]["inventories"][stage], inventory)
                core = proof[stage]["result"]
                compare_declaration(self, declaration, core["declarations"][0])
                for key in ("closure", "axioms", "auxiliaries", "unapproved"):
                    self.assertEqual(core[key], original[key])
        return declaration

    def test_conversions(self):
        lean = self.root / "Main.lean"
        lean.write_bytes((ROOT / "examples/larger.lean").read_bytes())
        self.main.write_bytes((ROOT / "examples/larger.lath").read_bytes())
        claims = []
        for command, path in (("import", lean), ("export", self.main), ("roundtrip", self.main)):
            row = self.cli(command, path)
            source = path.read_text()
            self.assertEqual(row["revisions"], {path.name: digest(source)})
            result = row["result"]
            claims.append(self.converted(result, path.suffix[1:], source, "larger"))
            if command == "import":
                self.assertEqual(result["text"], result["reconstructed"])
                self.assertIn("by adding one", result["text"])
            elif command == "export":
                self.assertEqual(result["text"], result["import"]["source"])
                self.assertIn("lt_add_one", result["text"])
        for declaration in claims[1:]:
            compare_declaration(self, claims[0], declaration)

        lean.write_text("import Mathlib.Data.Real.Basic\n#check True\n")
        result = self.cli("import", lean, status=1)["result"]
        self.assertEqual(result["status"], "unsupported")
        self.assertIsNone(result["text"])
        self.assertIs(result["converted"], False)
        self.assertIs(result["original"]["submitted"], False)
        self.assertIsNone(result["original"]["evidence"])
        self.assertEqual(result["source"], lean.read_text())
        self.main.write_text(OPEN)
        for command in ("export", "roundtrip"):
            result = self.cli(command, self.main, status=1)["result"]
            self.assertEqual(result["source"], OPEN)
            self.assertEqual(result["status"], "incomplete")
            self.assertIs(result["converted"], False)
            self.assertIs(result["verified"], False)
            if command == "export":
                self.assertIsNone(result["text"])

        lean.unlink()
        self.main.write_text(CLEAN)
        linked = self.lock()
        row = self.cli("roundtrip", self.root)
        result = row["result"]
        self.assertIs(result["verified"], True)
        self.assertEqual(result["scope"], "project")
        self.assertEqual(result["revision"], row["snapshot"])
        bundle = result["bundle"]
        self.assertEqual(bundle["format"], "lath.project")
        self.assertEqual(bundle["snapshot"], linked["snapshot"])
        self.assertEqual(bundle["lockSha256"], linked["lockSha256"])
        module, = bundle["modules"]
        self.assertEqual(module["revision"], digest(CLEAN))
        self.assertEqual(module["exports"], ["Study.Main.selfEqual"])
        item, = result["inventory"]
        self.assertEqual((item["id"], item["alias"]), ("Study.Main.selfEqual", "LathProject0"))
        self.assertEqual((item["closure"], item["dependencies"], item["axioms"]), ([], [], []))
        self.assertEqual(set(result["files"]), {self.main.name})
        self.assertIn("lemma selfEqual", result["files"][self.main.name])
        original = self.converted(result["conversion"], "lath", result["projection"], item["alias"])
        restored = self.converted(result["restored"], "lean", bundle["lean"], item["alias"])
        compare_declaration(self, original, restored)
        self.cli("roundtrip", self.root, "--budget", "0", status=2, issue="invalid_params")

    def test_article(self):
        source = 'title "Success"\n' + CLEAN + "reference selfEqual\n"
        self.main.write_text(source)
        output = self.root / "Output"
        tex = output / "article.tex"
        row = self.cli("doc", self.main, "--output", output, writes=(output, tex))
        result = row["result"]
        self.assertEqual(row["revisions"], {self.main.name: digest(source)})
        self.assertEqual(result["snapshot"], row["snapshot"])
        self.assertEqual((result["format"], result["version"]), ("lath.paper", 1))
        self.assertIs(result["verified"], True)
        self.assertEqual(result["state"], "verified")
        self.assertEqual(result["output"]["file"], tex.name)
        self.assertEqual(tex.read_bytes(), result["tex"].encode())
        self.assertEqual(result["output"]["sha256"], hash_file(tex))
        self.assertEqual(result["texSha256"], hash_file(tex))
        self.assertIn("Success", result["tex"])
        self.assertIn("Verified", result["tex"])
        key = "Projection.selfEqual"
        self.assertEqual(set(result["claims"]), {key})
        claim = result["claims"][key]
        self.assertEqual(claim["state"], "verified")
        self.assertIs(claim["verified"], True)
        self.checked(claim["proof"], ["LathPaper0XDecl0"])
        link, = result["references"]
        self.assertEqual(link["target"], key)
        self.assertEqual(result["tex"].count("\\label{" + link["label"] + "}"), 1)
        a, b = link["generated"]
        self.assertIn(link["label"], result["tex"].encode()[a:b].decode())
        self.cli("doc", self.main, "--output", output, status=2, issue="document.output")

        self.main.write_text(source.replace(CLEAN, OPEN))
        draft = self.cli("doc", self.main)["result"]
        self.assertEqual(draft["state"], "incomplete")
        self.assertIs(draft["verified"], False)
        self.assertEqual(draft["claims"][key]["state"], "incomplete")
        self.assertIn("Incomplete", draft["tex"])
        self.assertIsNone(draft["output"])
        self.main.write_text('title "Success"\ncite Unknown\n')
        self.cli("doc", self.main, status=2, issue="document.unresolved")

    def replay(self, groups):
        # Each transcript is executable, including its negative cases. A
        # missing, duplicated, skipped or renamed case is not a transcript.
        cases = [cls("test_" + method) for cls, names in groups for method in names.split()]
        ids = [case.id() for case in cases]
        self.assertTrue(ids)
        self.assertEqual(len(ids), len(set(ids)))
        class Replays(unittest.TextTestResult):
            def addSuccess(self, case):
                super().addSuccess(case)
                passed.append(case.id())

        passed = []
        log = io.StringIO()
        runner = unittest.TextTestRunner(stream=log, verbosity=2, resultclass=Replays)
        results = runner.run(unittest.TestSuite(cases))
        self.assertTrue(results.wasSuccessful(), log.getvalue())
        self.assertEqual(results.testsRun, len(ids))
        self.assertEqual(results.skipped, [])
        self.assertEqual(results.expectedFailures, [])
        self.assertFalse(results.shouldStop)
        self.assertEqual(passed, ids)
        print("U04 transcripts", *passed, flush=True)

    def test_streams(self):
        self.main.write_text(HOLE)
        params = dict(service.SELECT, source=HOLE, unit=self.main.name)
        records = [
            frame("inspect", params, identifier=1),
            frame("inspect", dict(params, verified=True), identifier=2),
            frame("apply", dict(params, replacement=FIX, revision=digest(HOLE)), identifier=3),
            frame("inspect", params, identifier=4),
        ]
        data = "".join(map(encode, records)).encode()
        cli = self.execute("inspect", self.main, "strict_bound", "s1", "--json")
        expected = json.loads(cli, object_pairs_hook=unique)
        self.assertEqual(expected["result"]["goal"], "a ≤ b")
        self.assertEqual(expected["revisions"], {self.main.name: digest(HOLE)})
        for client in ("serve", "editor", "agent"):
            raw = self.execute(client, "--timeout", "180", "--protocol", "2", data=data)
            replies = [json.loads(line, object_pairs_hook=unique) for line in raw.decode().splitlines()]
            self.assertEqual(len(replies), len(records))
            for ident, (status, method) in enumerate(((0, "inspect"), (2, "inspect"),
                                                      (2, ""), (0, "inspect")), 1):
                reply = replies[ident-1]
                codes = self.envelope(reply, method, status, ident)
                if status:
                    code = "invalid_params" if ident == 2 else "method_not_found"
                    self.assertEqual(reply["error"]["code"], code)
                    self.assertEqual(codes, [code])
                else:
                    self.assertTrue(dict(reply, id=None) == expected)
                if client == "serve":
                    self.calls.add(("serve", status == 0))
            if client == "serve":
                transcript = replies
            else:
                self.assertTrue(replies == transcript)
        # Includes real Content-Length frames, invalid UTF-16 ranges,
        # cancellation, stale replies, recovery and clean shutdown.
        self.replay([(editor.EditorTests, "lsp")])
        self.calls.update({("lsp", True), ("lsp", False)})

    def test_compatibility(self):
        term = "x + 2 * y"
        parsed = expr(term)
        answer = json.loads(self.execute("term", data=term.encode()), object_pairs_hook=unique)
        self.assertEqual(answer, {"expr": syntax_expr(parsed), "text": str(parsed)})
        bad = json.loads(self.execute("term", data=b"x +", status=2), object_pairs_hook=unique)
        self.assertEqual(set(bad), {"error"})
        self.assertEqual(bad["error"]["offset"], 3)
        self.assertEqual(bad["error"]["message"], "expected an atom")
        self.replay([
            (legacy.ArithmeticDifferentialTests,
             "harvested_terms seeded_terms_and_trailing_garbage binding_power_and_canonicalization "
             "invalid_terms reference_limits"),
            (legacy.LosslessSourceTests, "contiguous_utf8_spans_rebuild_exact_input hidden_line_break_is_not_part_of_a_comment"),
            (legacy.DefinitionDifferentialTests, "ir_and_emitted_request rejects_beyond_the_migration_subset"),
            (service.ServiceTests, "protocol recovery repair semantics schema guides python_oracle public roundtrip"),
            (repairs.RepairTests, "transcript draft"),
        ])
