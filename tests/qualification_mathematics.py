"""U03. Check the fixed public cases, actual evidence and every reporting surface."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tests.qualification_modules import BINARY, MANIFEST, snapshot, unique


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/mathematical"
CLASSES = ("proof", "counterexample", "property", "rejection", "roundTrip",
           "axiomDependency", "semanticPreservation", "regression", "performance")
EXAMPLE = "lemma selfEqual\n  let n : ℕ\n  show n = n\nproof\n  by reflexivity\nend\n"
MANUSCRIPT = EXAMPLE.encode()
GAP = MANUSCRIPT.replace(b"reflexivity", b"?gap")


def digest(raw):
    return sha256(raw).hexdigest()


def encode(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique)


def stable(value):
    """Remove known protocol noise without losing named declarations or changes."""
    if isinstance(value, list):
        return [stable(item) for item in value]
    if not isinstance(value, dict):
        return value
    result = {key: stable(item) for key, item in value.items()}
    if (result.get("version") == 2 and isinstance(result.get("method"), str)
            and isinstance(result.get("params"), dict) and type(result.get("id")) is int):
        del result["id"]
    times = result.get("timingsNs")
    if isinstance(times, dict) and set(times) == {"audit", "elaboration", "search"}:
        failure = (result.get("status") in ("audit_failed", "rejected") and "declarations" not in result
                   and isinstance(result.get("diagnostics"), list) and result["diagnostics"])
        if isinstance(result.get("status"), str) and (isinstance(result.get("declarations"), list) or failure):
            assert all(type(t) is int and t >= 0 for t in times.values())
            del result["timingsNs"]
    if isinstance(times, list) and result.get("workload") == "completion.inspect":
        assert times and all(type(t) is int and t >= 0 for t in times)
        del result["timingsNs"]
    return result


def fixture(name):
    return (FIXTURES / f"{name}.json").read_bytes()


class MathematicalTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.target = self.root / "Main.lath"
        self.target.write_bytes(MANUSCRIPT)
        self.data = self.root / "cases.json"
        self.lock = self.root / "lath.lock"
        self.manifest = self.root / "lath.toml"

    def run_command(self, args, code=0, *, raw=b"", setup=False, env=None):
        before = snapshot(self.root)
        call = subprocess.run([BINARY, *args], input=raw, capture_output=True,
                              timeout=1200, cwd=ROOT, env=env)
        if not setup:
            self.assertEqual(snapshot(self.root), before)
        self.assertEqual((call.returncode, call.stderr), (code, b""), (args, call.stdout[:700]))
        return call.stdout

    def project(self, paths=("cases.json",)):
        suffix = "\n[test]\ncases = " + json.dumps(paths) + "\n" if paths else ""
        self.manifest.write_text(MANIFEST + suffix)
        lock = decode(self.run_command(["build", self.root, "--lock"], setup=True))
        self.assertEqual(lock["lockSha256"], digest(self.lock.read_bytes()))

    def views(self, path, code, *options):
        args = ["test", path, *options]
        reply = decode(self.run_command([*args, "--json"], code))
        self.assertEqual((reply["command"], reply["version"], reply["exitCode"]), ("test", 2, code))
        self.assertIsNone(reply["id"])
        # Parse the independent human invocation in its entirety, including
        # raw proof data, case-level failures and the final summary.
        lines = self.run_command(args, code).rstrip(b"\n").split(b"\n")
        result = reply["result"] or {}
        rows = result.get("cases", [])
        self.assertEqual(lines.pop().split(b"\t"),
                         [b"summary", str(code).encode(), str(len(rows)).encode(), encode(reply["snapshot"])])
        if result:
            self.assertEqual(result["count"], len(rows))
            self.assertIsNone(reply["error"])
            self.assertTrue(rows)
            self.assertEqual("document" in result, not self.manifest.exists())
            self.assertEqual(result["exitCode"], code)
            self.assertIs(result["verified"], False)
            self.assertEqual(len({row["id"] for row in rows}), len(rows))
            self.assertEqual(max(row["exitCode"] for row in rows), code)
            self.assertEqual(reply["revisions"], {f.name: digest(f.read_bytes())
                                                  for f in self.root.glob("*.lath")})
        else:
            self.assertGreaterEqual(code, 2)
            self.assertTrue(reply["error"]["code"])
        for row in rows:
            status, kind, name, body = lines.pop(0).split(b"\t")
            self.assertEqual((status.decode(), decode(kind), decode(name)), (row["status"], row["class"], row["id"]))
            human = decode(body)
            for rec in (row, human):
                self.assertIs(rec["verified"], False)
                self.assertIs(rec["passed"], rec["exitCode"] == 0)
                self.assertEqual(rec["fileSha256"], digest((self.root / rec["file"]).read_bytes()))
                if not rec["file"].endswith(".lath"):
                    original = dict(rec["input"], id=rec["id"], **{"class": rec["class"]})
                else:
                    original = rec["input"]
                self.assertEqual(rec["inputSha256"], digest(encode(original)))
                self.assertEqual(rec["evidenceSha256"], digest(encode(stable(rec["evidence"]))))
                if rec["class"] == "performance" and rec["exitCode"] < 2:
                    self.performance(rec)
            self.assertEqual(digest(encode(stable(row))), digest(encode(stable(human))), row["id"])
        if "document" in result:
            tag, body = lines.pop(0).split(b"\t")
            self.assertEqual(tag, b"document")
            for document in (result["document"], decode(body)):
                pin = digest(encode(stable(document)))
                self.assertEqual({r["evidence"]["documentSha256"] for r in rows}, {pin})
        for issue in reply["diagnostics"]:
            tag, body = lines.pop(0).split(b"\t")
            self.assertEqual((tag, decode(body)), (b"diagnostic", issue))
        self.assertEqual(lines, [])
        return reply

    def performance(self, row):
        raw, test = row["evidence"], row["input"]
        self.assertEqual(raw["workload"], "completion.inspect")
        self.assertEqual(raw["revision"], digest(test["source"].encode()))
        self.assertEqual(len(raw["timingsNs"]), test["samples"])
        self.assertEqual(len(raw["samples"]), test["samples"])
        self.assertTrue(row["observed"]["correct"])
        for i, (timing, sample) in enumerate(zip(raw["timingsNs"], raw["samples"], strict=True)):
            self.assertIs(type(timing), int)
            self.assertGreater(timing, 0)
            self.assertEqual(sample["index"], i)
            self.assertIs(sample["withinBudget"], timing <= test["maxNs"])
            self.assertTrue(sample["correct"])
            out = raw["outputs"][sample["output"]]
            self.assertEqual(digest(encode(out)), sample["output"])
            self.assertEqual(out["emission"]["names"], test["names"])
            self.assertIs(out["verified"], False)
        self.assertEqual(row["observed"]["terms"], test["terms"])
        print("U03 performance samples in ns", raw["timingsNs"], "budget", test["maxNs"])

    def published(self, passing):
        code = 0 if passing else 1
        raw = fixture("pass" if passing else "fail")
        self.data.write_bytes(raw)
        self.project()
        reply = self.views(self.root, code)
        rows = reply["result"]["cases"]
        self.assertEqual([r["id"] for r in rows], list(CLASSES))
        self.assertEqual([r["class"] for r in rows], list(CLASSES))
        self.assertEqual([r["exitCode"] for r in rows], [code] * 9)
        self.assertEqual([r["status"] for r in rows], ["passed" if passing else "failed"] * 9)
        self.assertEqual([r["code"] for r in reply["diagnostics"]], ["test.failed"] * (0 if passing else 9))
        if not passing:
            self.assertCountEqual([r["evidence"]["case"] for r in reply["diagnostics"]], CLASSES)
        for row, case in zip(rows, decode(raw)["cases"], strict=True):
            self.assertEqual(row["inputSha256"], digest(encode(case)))
            self.assertIs(row["passed"], passing)
            self.assertIsNotNone(row["expected"])
            self.assertIsNotNone(row["observed"])
            self.assertIsInstance(row["diagnostics"], list)
            print("U03", row["id"], row["status"], row["evidenceSha256"])
        proof, witness, prop, reject, trip, inventory, same, regression, speed = rows
        self.assertIs(proof["observed"]["verified"], passing)
        self.assertEqual(proof["expected"]["names"], ["reverseEquality"])
        self.assertEqual(witness["input"]["claim"], "∀ n : ℕ, ¬(n * n + 1 = 10)")
        self.assertEqual(witness["observed"]["witness"], 3 if passing else 4)
        self.assertIs(witness["observed"]["refuted"], passing)
        self.assertEqual(prop["input"]["seed"], 42)
        self.assertIs(prop["observed"]["verified"], False)
        self.assertIs(prop["observed"]["samplesChecked"], True)
        self.assertEqual(prop["observed"]["samples"],
                         [{"input": n, "value": n*n+1} for n in (5, 6, 2, 7)])
        self.assertEqual(len(prop["observed"]["disagreements"]), 0 if passing else 4)
        a = GAP.index(b"?gap")
        self.assertEqual(reject["observed"], {"code": "proof.hole", "span": [a, a+4], "stage": "resolve"})
        self.assertEqual(trip["observed"]["class"], "natural")
        self.assertIs(trip["observed"]["agreement"], True)
        self.assertEqual(trip["observed"]["names"], ["selfEqual"])
        self.assertIs(inventory["expected"] == inventory["observed"], passing)
        self.assertIs(same["observed"]["statementPreserved"], passing)
        self.assertEqual(same["observed"]["mutations"], [
            {"differences": [{"declaration": "next", "code": "definition.changed"}]}])
        self.assertIs(regression["observed"]["corrected"]["statementPreserved"], passing)
        self.assertEqual(regression["observed"]["failure"]["state"], "rejected")
        self.assertIs(speed["observed"]["withinBudget"], passing)

    def test_classes(self):
        self.published(True)

    def test_failures(self):
        self.published(False)

    def test_standalone(self):
        self.target.write_bytes(MANUSCRIPT + EXAMPLE.replace("selfEqual", "other").encode())
        success = self.views(self.target, 0)
        self.assertEqual([r["id"] for r in success["result"]["cases"]], ["selfEqual", "other"])
        self.assertTrue(success["result"]["document"]["audit"]["audited"])
        self.assertTrue(all(r["class"] == "proof" for r in success["result"]["cases"]))
        self.target.write_bytes(GAP)
        incomplete = self.views(self.target, 1)
        self.assertEqual(incomplete["result"]["cases"][0]["observed"]["state"], "incomplete")
        self.assertIn("proof.hole", [r["code"] for r in incomplete["result"]["document"]["diagnostics"]])
        self.target.write_text("-- There is no declaration here.\n")
        self.assertEqual(self.views(self.target, 2)["error"]["code"], "test.empty")

    def test_lean_errors(self):
        source = "lemma same\n  let m : ℕ\n  show m = m\nproof\n  by Lean Nat.zero_le m\nend\n"
        self.assertEqual(source.encode()[46:68], b"by Lean Nat.zero_le m\n")
        error = {"code": "proof.rejected", "span": [46, 68]}
        pair = {"id": "badTerm", "class": "regression", "failure": source,
                "corrected": source.replace("Lean Nat.zero_le m", "reflexivity"),
                "expected": {"state": "rejected", "diagnostics": [error]}}
        wrong = dict(pair, id="offByOne", expected={"state": "rejected",
                                                    "diagnostics": [dict(error, span=[46, 67])]})
        reject = {"id": "leanError", "class": "rejection", "source": source, "stage": "verify", **error}
        self.data.write_bytes(encode({"version": 1, "cases": [pair, wrong, reject]}))
        self.project()
        rows = self.views(self.root, 1)["result"]["cases"]
        self.assertEqual([row["exitCode"] for row in rows], [0, 1, 0])
        for row in rows[:2]:
            self.assertEqual(row["observed"]["failure"], pair["expected"])
            self.assertIs(row["observed"]["corrected"]["statementPreserved"], True)
            diagnostics = row["evidence"]["failure"]["diagnostics"][0]["diagnostics"]
            self.assertTrue(any(d.get("span") == [46, 68] and "0 ≤ m" in d["message"]
                                and "m = m" in d["message"] for d in diagnostics))
        self.assertEqual(rows[-1]["observed"], dict(error, stage="verify"))

    def test_project(self):
        base = self.root / "Base.lath"
        base.write_text("define one : ℕ = 1\n")
        self.target.write_text("import Base\ndefine successor : ℕ = Base.one + 1\n")
        self.project(())
        initial = self.views(self.root, 0)
        same = self.views(self.target, 0, "--root", self.root)
        self.assertEqual(initial["snapshot"], same["snapshot"])
        self.assertEqual([r["id"] for r in same["result"]["cases"]], ["Study.Base.one", "Study.Main.successor"])
        self.assertEqual([r["evidenceSha256"] for r in same["result"]["cases"]],
                         [r["evidenceSha256"] for r in initial["result"]["cases"]])
        for r in initial["result"]["cases"]:
            self.assertTrue(r["evidence"]["proof"]["audit"]["audited"])
        base.write_bytes(GAP)
        self.target.write_text("import Base\n" + EXAMPLE.replace("selfEqual", "uses").replace(
            "let n : ℕ\n  show n = n", "show ∀ n : ℕ, n = n").replace("reflexivity", "Base.selfEqual"))
        stale = self.views(self.root, 2, "--snapshot", initial["snapshot"])
        self.assertEqual(stale["error"]["code"], "edit.conflict")
        blocked = self.views(self.root, 1)
        self.assertEqual([r["exitCode"] for r in blocked["result"]["cases"]], [1, 1])
        self.lock.write_bytes(self.lock.read_bytes() + b"\n")
        self.assertEqual(self.views(self.root, 2)["error"]["code"], "package.lock_mismatch")

    def test_qualified_names(self):
        original = (ROOT / "crates/lath/examples/project_conversion/Seed.lath").read_bytes()
        self.target.rename(self.root / "Seed.lath")
        self.target = self.root / "Seed.lath"
        self.target.write_bytes(original)
        self.manifest.write_text(MANIFEST.replace("Study", "Number"))
        self.run_command(["build", self.root, "--lock"], setup=True)
        report = self.views(self.root, 0)
        rows = report["result"]["cases"]
        labels = ["hidden", "step", "value", "next", "inner", "fixed", "twin"]
        ids = ["Number.Base." + label for label in labels]
        self.assertEqual([row["id"] for row in rows], ids)
        direct = [[], [], [0, 1], [2], [2], [2, 4], [2]]
        for i, row in enumerate(rows):
            claim = row["evidence"]
            self.assertEqual(claim["name"], labels[i])
            self.assertEqual(claim["id"], ids[i])
            self.assertEqual(claim["state"], "verified")
            self.assertEqual(claim["dependencies"], sorted(ids[k] for k in direct[i]))
            self.assertIs(claim["verified"], True)
            origins = claim["projection"]["origins"]
            self.assertEqual(origins[-1]["id"], ids[i])
            for entry in origins:
                index = ids.index(entry["id"])
                self.assertEqual(entry["path"], "Seed.lath")
                self.assertEqual(entry["revision"], digest(original))
                self.assertEqual(entry["name"], f"LathPaper0XDecl{index}")
                self.assertIn(labels[index].encode(), original[slice(*entry["source"])])
            proof = claim["proof"]
            self.assertIs(proof["audit"]["comparison"]["corresponds"], True)
            for side in ("first", "second"):
                endpoint = proof[side]["result"]
                self.assertEqual(endpoint["status"], "accepted")
                self.assertEqual([decl["name"] for decl in endpoint["declarations"]],
                                 [entry["name"] for entry in origins])
        self.assertEqual(self.target.read_bytes(), original)
        # Only the private proof's goal changes. The proof of fixed imports
        # that result, whereas the independent twin must stay checked.
        changed = original.replace(b"show value = value", b"show value = value + 1", 1)
        self.assertNotEqual(changed, original)
        self.target.write_bytes(changed)
        altered = self.views(self.root, 1)
        self.assertNotEqual(altered["snapshot"], report["snapshot"])
        self.assertEqual([r["id"] for r in altered["result"]["cases"]], ids)
        self.assertEqual([r["exitCode"] for r in altered["result"]["cases"]], [0, 0, 0, 0, 1, 1, 0])

    def test_inventory(self):
        example = decode(fixture("pass"))["cases"][3]
        self.project()
        self.assertEqual(self.views(self.root, 2)["error"]["code"], "test.missing")
        for code, raw in [
            ("test.empty", encode({"version": 1, "cases": []})),
            ("test.invalid", b'{"version":1,"version":1,"cases":[]}'),
            ("test.invalid", b'{"version":1,"cases":[{"id":"a","i\\u0064":"b"}]}'),
            ("test.invalid", b'{"version":true,"cases":[]}'),
            ("test.invalid", b'{"version":1,"cases":[],"override":true}'),
            ("test.invalid", b'{"version":1,"cases":[null]}'),
            ("test.invalid", encode({"version": 1, "cases": [dict(example, id=" ")]})),
            ("test.invalid", b"{"),
            ("test.duplicate", encode({"version": 1, "cases": [example, example]})),
            ("test.skipped", encode({"version": 1, "cases": [dict(example, skip=True)]})),
            ("test.skipped", encode({"version": 1, "cases": [dict(example, skipped=False)]})),
        ]:
            with self.subTest(code=code, prefix=raw[:55]):
                self.data.write_bytes(raw)
                reply = self.views(self.root, 2)
                self.assertEqual(reply["error"]["code"], code)
                self.assertIsNone(reply["result"])
        self.data.write_bytes(encode({"version": 1, "cases": [example]}))
        one = self.views(self.root, 0)
        self.data.write_bytes(encode({"version": 1, "cases": [
            dict(example, id="first"), dict(example, id="wrong", command="must never execute"),
            dict(example, id="unrecognized", **{"class": "shell"}), dict(example, id="last"),
        ]}))
        stale = self.views(self.root, 2, "--snapshot", one["snapshot"])
        self.assertEqual(stale["error"]["code"], "edit.conflict")
        mixed = self.views(self.root, 2)
        self.assertEqual(mixed["revisions"], one["revisions"])
        self.assertNotEqual(mixed["snapshot"], one["snapshot"])
        self.assertEqual([r["exitCode"] for r in mixed["result"]["cases"]], [0, 2, 2, 0])
        self.assertEqual([r["code"] for r in mixed["diagnostics"]], ["test.invalid"] * 2)
        second = self.root / "earlier.json"
        second.write_bytes(encode({"version": 1, "cases": [dict(example, id="first")]}))
        self.project(("cases.json", "earlier.json"))
        self.assertEqual(self.views(self.root, 2)["error"]["code"], "test.duplicate")
        self.data.write_bytes(encode({"version": 1, "cases": [dict(example, id="second")]}))
        many = self.views(self.root, 0)
        self.assertEqual([r["id"] for r in many["result"]["cases"]], ["second", "first"])
        self.target.unlink()
        self.assertEqual(self.views(self.root, 2)["error"]["code"], "package.empty")

    def test_transports(self):
        data = decode(fixture("pass"))
        data["cases"] = [data["cases"][i] for i in (2, 3, 8)]
        self.data.write_bytes(encode(data))
        self.project()
        file = self.views(self.target, 0)
        params = {"source": MANUSCRIPT.decode(), "unit": self.target.name,
                  "revision": digest(MANUSCRIPT), "snapshot": file["snapshot"]}
        calls = [params, dict(params, snapshot="0"*64), dict(params, verified=True),
                 dict(params, source=GAP.decode()), params]
        packet = b"".join(encode(dict(method="test", id=i, version=2, params=p)) + b"\n"
                          for i, p in enumerate(calls))
        for service in ("serve", "editor", "agent"):
            output = self.run_command([service, "--protocol", "2", "--root", self.root], raw=packet)
            replies = [decode(line) for line in output.split(b"\n") if line]
            self.assertEqual([r["id"] for r in replies], list(range(len(calls))))
            self.assertEqual([r["exitCode"] for r in replies], [0, 2, 2, 2, 0])
            self.assertEqual([r["error"]["code"] for r in replies[1:4]],
                             ["edit.conflict", "invalid_params", "edit.conflict"])
            for reply in (replies[0], replies[-1]):
                self.assertEqual(digest(encode(stable(dict(reply, id=None)))), digest(encode(stable(file))))
        unavailable = decode(self.run_command(["test", self.target, "--json"], 3,
                                               env=dict(os.environ, LEAN_PATH=str(self.root))))
        self.assertEqual(unavailable["error"]["code"], "package.environment")
        self.assertIsNone(unavailable["result"])

    def test_rust_controls(self):
        controls = {
            "comparison": ("inventory_requires_exact_maps", "mutations_require_typed_differences",
                           "regression_keeps_exact_failure_ranges"),
            "controls": ("invalid_controls", "precise_rejections", "independent_measurements",
                         "missing_conversion_evidence"),
            "sampling": ("strict_cases", "independent_samples", "witness_scope", "checked_samples"),
            "inventory": ("digest_preserves_authored_names", "reject_incomplete_results"),
        }
        expected = [f"service::testing::{group}::tests::{test}"
                    for group, tests in controls.items() for test in tests]
        rust = subprocess.run(["cargo", "test", "--locked", "--offline", "--lib", "--release",
                               "--features", "qualification", "--", "service::testing::", "--test-threads=1"],
                              cwd=ROOT, capture_output=True, text=True, timeout=1200)
        self.assertEqual(rust.returncode, 0, rust.stderr[-1000:] + rust.stdout[-1700:])
        self.assertCountEqual(re.findall(r"^test (\S+) \.\.\. ok$", rust.stdout, re.MULTILINE), expected)
        self.assertIn(f"{len(expected)} passed; 0 failed; 0 ignored;", rust.stdout)
        print("U03 Rust controls", *expected)
