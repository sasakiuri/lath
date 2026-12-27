"""A01 public service transcripts. No fixture may supply executable input."""

from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from lath.backend import LeanWorker
from lath.editor import edit, inspect_step
from lath.server import respond, serve
from tests.qualification_modules import BINARY, MANIFEST, snapshot, unique
from tests.test_check import BOUND, LARGER, MISTAKE
from tests.test_natural_editor import SIMPLE


ROOT = Path(__file__).resolve().parents[1]
SCHEMA = ROOT / "docs/specification/service.schema.json"
EXAMPLES = ROOT / "examples"
FIX = "a ≤ b  by hab"
BAD_REVISION = "35c482441f83483f84f72b8b88c0ab8679550a7a0e895b23c1236b75d8b5c9a2"
HOLE = BOUND.replace("by hab", "by ?first")
SELECT = {"declaration": "strict_bound", "step": "s1"}
KEYS = {"version", "id", "command", "exitCode", "snapshot", "revisions",
        "identityReason", "diagnostics", "result", "error"}


def digest(source):
    return sha256(source.encode()).hexdigest()


def frame(command, data, version=2, identifier=42):
    return {"version": version, "id": identifier, "method": command, "params": data}


def encode(item):
    return (item if isinstance(item, str) else json.dumps(item, ensure_ascii=False)) + "\n"


def transcript():
    doc = (ROOT / "docs/protocol.md").read_text()
    return [json.loads(row, object_pairs_hook=unique)
            for row in doc.split("```json\n", 1)[1].split("```", 1)[0].splitlines()]


def execute(args, stdin=b""):
    return subprocess.run([BINARY, *args], cwd=ROOT, input=stdin,
                          capture_output=True, timeout=900)


class ServiceTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.main = self.root / "Main.lath"

    def envelope(self, response):
        self.assertEqual(set(response), KEYS)
        self.assertEqual(response["version"], 2)
        self.assertIs(type(response["exitCode"]), int)
        self.assertIn(response["exitCode"], range(4))
        self.assertIsInstance(response["command"], str)
        self.assertNotEqual(response["result"] is None, response["error"] is None)
        if response["snapshot"] is None:
            self.assertIsNone(response["revisions"])
            self.assertTrue(response["identityReason"])
        else:
            self.assertIsNone(response["identityReason"])
            self.assertRegex(response["snapshot"], "^[0-9a-f]{64}$")
            self.assertTrue(response["revisions"])
            for revision in response["revisions"].values():
                self.assertRegex(revision, "^[0-9a-f]{64}$")
        self.assertIsInstance(response["diagnostics"], list)
        for d in response["diagnostics"]:
            for field in ("code", "category", "severity", "message", "file",
                          "span", "related", "suggestions"):
                self.assertIn(field, d)
            if d["span"] is not None:
                a, b = d["span"]
                self.assertTrue(0 <= a <= b)
        if response["exitCode"] in (2, 3):
            self.assertTrue(response["diagnostics"])
            self.assertFalse((response["result"] or {}).get("verified", False))

        result = response["result"] or {}
        if response["command"] == "apply" and result:
            self.assertIs(result["applied"], response["exitCode"] == 0)
            if result["applied"]:
                self.assertEqual(result["newRevision"], digest(result["source"]))
                self.assertEqual(result["newRevision"], result["after"]["revision"])
                self.assertRegex(result["newSnapshot"], "^[0-9a-f]{64}$")
                self.assertTrue(result["verified"] or result["stepAudit"]["verified"])
            else:
                self.assertIsNone(result["newRevision"])
                self.assertIsNone(result["newSnapshot"])
        if result.get("verified") is True:
            self.assertEqual(response["exitCode"], 0)
            self.assertIn(response["command"], ("try", "apply", "verify", "compare", "roundtrip"))
            self.checked(result.get("after", result.get("replay", result)))
        if (result.get("stepAudit") or {}).get("verified") is True:
            self.assertIn(response["command"], ("try", "apply"))
            self.assertIs(result["verified"], False)
            self.checked(result["stepAudit"]["report"])

    def checked(self, proof):
        definitions = json.loads(SCHEMA.read_text(), object_pairs_hook=unique)["$defs"]

        def require(row, shape):
            for key in shape["required"]:
                self.assertIn(key, row)
                self.assertIsNotNone(row[key], key)

        require(proof, definitions["checked"])
        require(proof, definitions["checkedCompletion"])
        self.assertIs(proof["verified"], True)
        self.assertEqual(proof["state"], "verified")
        self.assertEqual(proof["completion"]["evidence"], "checked")
        self.assertIs(proof["audit"]["audited"], True)
        self.assertIs(proof["audit"]["comparison"]["corresponds"], True)
        for stage in ("first", "second"):
            endpoint = proof[stage]
            require(endpoint, definitions["endpoint"])
            shape = definitions["endpoint"]["properties"]
            require(endpoint["request"], shape["request"])
            require(endpoint["result"], shape["result"])
            self.assertEqual(endpoint["result"]["status"], "accepted")
            self.assertTrue(endpoint["result"]["declarations"])
            for decl in endpoint["result"]["declarations"]:
                require(decl, shape["result"]["properties"]["declarations"]["items"])

    def cli(self, command, *args, exit_code=0):
        before = snapshot(self.root)
        p = execute([command, *args, "--json"])
        self.assertEqual(snapshot(self.root), before)
        self.assertEqual(p.stderr, b"")
        self.assertEqual(p.returncode, exit_code, (command, p.stdout[:600]))
        response = json.loads(p.stdout, object_pairs_hook=unique)
        self.envelope(response)
        self.assertEqual((response["id"], response["command"], response["exitCode"]),
                         (None, command, exit_code))
        return response

    def stream(self, command, requests, *args):
        before = snapshot(self.root)
        data = "".join(map(encode, requests)).encode()
        p = execute([command, *args], data)
        self.assertEqual(snapshot(self.root), before)
        self.assertEqual((p.returncode, p.stderr), (0, b""))
        replies = [json.loads(row, object_pairs_hook=unique) for row in p.stdout.splitlines()]
        self.assertEqual(len(replies), len(requests))
        for reply in replies:
            if reply["version"] == 2:
                self.envelope(reply)
            else:
                self.assertEqual(reply["version"], 1)
                self.assertIn(set(reply), ({"version", "id", "error"}, {"version", "id", "result"}))
        return replies

    def test_protocol(self):
        packets = transcript()
        self.assertEqual([req["method"] for req in packets], ["capabilities", "search", "verify"])
        for link in ("serve", "editor", "agent"):
            replies = self.stream(link, packets, "--timeout", "180", "--protocol", "1")
            self.assertEqual([msg["id"] for msg in replies], [1, 2, 3])
            caps, proposed, checked = [msg["result"] for msg in replies]
            self.assertEqual(set(caps["methods"]), {"ir", "inspect", "search", "try", "verify",
                                                   "capabilities", "roundtrip"})
            self.assertTrue(caps["lean"])
            choice = proposed["candidates"][0]
            self.assertEqual(choice["reference"], "add_comm x y")
            self.assertEqual(choice["method"], "commutativity of addition")
            self.assertEqual(choice["remaining"], [])
            self.assertIs(choice["verified"], False)
            self.assertIs(proposed["verified"], False)
            self.assertIs(checked["verified"], True)
            step = checked["declarations"][0]["steps"][0]
            self.assertEqual(step["method"], choice["method"])
            self.assertIn("add_comm", step["completion"]["term"])
            self.assertTrue(checked["lean"]["search"]["swap"])
            print("A01 version 1", link, choice["reference"])

    def test_recovery(self):
        packet = frame("ir", {"source": HOLE}, 1)
        invalid = ["{", dict(packet, version=2), dict(packet, id=True),
                   dict(packet, method="apply"), dict(packet, params={"source": 42}),
                   dict(packet, params={"source": "theorem bad"}), packet]
        out = io.StringIO()
        self.assertEqual(serve([encode(s) for s in invalid], out), 0)
        reference = [json.loads(line) for line in out.getvalue().splitlines()]
        codes = ["parse_error", "unsupported_version", "invalid_request",
                 "method_not_found", "invalid_params", "syntax.unsupported"]
        for replies in (reference, self.stream("serve", invalid, "--protocol", "1")):
            self.assertEqual([r["error"]["code"] for r in replies[:-1]], codes)
            self.assertEqual(replies[-1]["result"]["obligations"][0]["ref"], "strict_bound.s1")
        request = frame("inspect", {**SELECT, "source": BOUND})
        malformed = []
        for key in request:
            malformed.append({k: v for k, v in request.items() if k != key})
        for key in request["params"]:
            malformed.append(dict(request, params={k: v for k, v in request["params"].items() if k != key}))
        for field, value in (("budget", 4097), ("budget", True), ("budget", -1),
                             ("unit", "../x.lath"), ("unit", "/tmp/Main.lath"), ("path", "Main.lath"),
                             ("source", None), ("verified", True), ("against", BOUND)):
            malformed.append(dict(request, params=request["params"] | {field: value}))
        malformed += [frame("try", {**request["params"], "replacement": FIX}),
                      frame("compare", {"source": BOUND}), dict(request, id=False),
                      dict(request, result={}), dict(request, version=3),
                      encode(request).replace('"id":', '"id": 1, "id":').strip(),
                      encode(request).replace('"source":', '"source":"fake", "source":').strip()]
        for kind in ("editor", "agent", "serve"):
            replies = self.stream(kind, malformed + [request, request], "--protocol", "2")
            for reply in replies[:-2]:
                self.assertEqual(reply["exitCode"], 2)
                self.assertIsNone(reply["result"])
            self.assertEqual(replies[-1], replies[-2])
            self.assertEqual(replies[-1]["result"]["goal"], "a ≤ b")
        print("A01 malformed", len(malformed), "per stream")

    def test_shared_views(self):
        cases = [
            ("inspect", BOUND, SELECT),
            ("search", HOLE, dict(SELECT, step="?first")),
            ("search", LARGER, dict(declaration="larger", step="s1")),
            ("inspect", MISTAKE, dict(SELECT, step="line:8")),
            ("search", SIMPLE, dict(declaration="next_real", step="s1")),
            ("explain", BOUND, SELECT),
            ("ir", BOUND, {}),
        ]
        requests = [frame(method, {"source": source, **params}) for method, source, params in cases]
        shared = self.stream("serve", requests)
        for client in ("agent", "editor"):
            self.assertEqual(self.stream(client, requests), shared)
        for (method, source, params), reply in zip(cases, shared, strict=True):
            self.main.write_bytes(source.encode())
            args = [self.main, *params.values()]
            one = self.cli(method, *args)
            self.assertTrue(one == dict(reply, id=None), f"{method} snapshot or response differs")
            self.assertEqual(one["revisions"], {"Main.lath": digest(source)})
            result = one["result"]
            self.assertIs(result["verified"], False)
            if method in ("inspect", "search"):
                old = inspect_step(source, params["declaration"], params["step"], search=method == "search")
                for key in ("goal", "variables", "assumptions", "revision"):
                    self.assertEqual(result[key], old[key], (method, key))
                if method == "search":
                    self.assertEqual(result["candidates"][0]["reference"], old["candidates"][0]["reference"])
                    self.assertTrue(all(c["verified"] is False for c in result["candidates"]))
        self.main.write_text(SIMPLE)
        limited = self.cli("search", self.main, "next_real", "s1", "--budget", "0")
        self.assertEqual(limited["result"]["completion"]["work"], 0)
        self.assertEqual(limited["result"]["candidates"], [])
        self.assertNotEqual(limited["snapshot"], shared[4]["snapshot"])

    def test_environment(self):
        # The host refuses an unpinned search root before launching Lean.
        # Read-only local operations are still available on the same input.
        self.main.write_text(BOUND)
        request = frame("verify", {"source": BOUND})
        with patch.dict(os.environ, LEAN_PATH=str(self.root)):
            cli = self.cli("verify", self.main, exit_code=3)
            self.assertEqual(cli["error"]["code"], "package.environment")
            self.assertIsNone(cli["result"])
            for client in ("editor", "agent", "serve"):
                failed, local = self.stream(client, [request, frame("ir", {"source": BOUND})])
                self.assertEqual(dict(failed, id=None), cli)
                self.assertEqual(local["snapshot"], cli["snapshot"])
                self.assertEqual(local["exitCode"], 0)
                self.assertIs(local["result"]["verified"], False)
        print("A01 changed environment withheld all worker results")

    def test_locked_project(self):
        (self.root / "lath.toml").write_text(MANIFEST + "\n[search]\nbudget = 64\n")
        self.main.write_text(BOUND)
        self.cli("inspect", self.main, "strict_bound", "s1", exit_code=2)
        build = execute(["build", self.root, "--lock"])
        self.assertEqual(build.returncode, 0, build.stdout[:300])
        request = frame("inspect", {"source": BOUND, "unit": self.main.name, **SELECT})
        reply = self.cli("inspect", self.main, *SELECT.values(), "--root", self.root)
        self.assertEqual(reply["result"]["completion"]["budget"], 64)
        for client in ("serve", "editor", "agent"):
            actual, = self.stream(client, [request], "--root", self.root)
            self.assertTrue(reply == dict(actual, id=None))
        (self.root / "New.lath").write_text("define extra : ℕ = 3\n")
        current = self.cli("inspect", self.main, *SELECT.values())
        self.assertNotEqual(current["snapshot"], reply["snapshot"])
        self.assertEqual(len(current["revisions"]), 2)
        stale = self.cli("inspect", self.main, *SELECT.values(), "--snapshot", reply["snapshot"], exit_code=2)
        self.assertEqual(stale["error"]["code"], "edit.conflict")
        self.main.write_text(MISTAKE)
        conflict, = self.stream("editor", [request], "--root", self.root)
        self.assertEqual(conflict["exitCode"], 2)
        self.assertEqual(conflict["error"]["code"], "edit.conflict")
        (self.root / "lath.lock").write_bytes(b"{}\n")
        self.cli("inspect", self.main, *SELECT.values(), exit_code=2)
        (self.root / "lath.toml").write_text(MANIFEST + "\n[search]\nbudget = 5000\n")
        self.cli("inspect", self.main, *SELECT.values(), exit_code=2)

    def test_repair(self):
        # The original transcript at 37fda88 predates the preferred spelling.
        old = MISTAKE.replace("  calculation\n", "  calc\n")
        repaired = BOUND.replace("  calculation\n", "  calc\n")
        self.assertEqual(digest(old), BAD_REVISION)
        self.assertEqual(digest(repaired), "69c4b8ed2242b0fa0f7cffef9fd3b6207e58b7a9fe516a8b376f895895cdc89d")
        doc = (ROOT / "docs/validation.md").read_text()
        expected = json.loads(doc.split("```json\n", 1)[1].split("```", 1)[0], object_pairs_hook=unique)
        draft = self.root / "draft"
        draft.write_text(old)
        inspect = self.cli("inspect", draft, *SELECT.values())
        diagnostic = inspect["result"]["diagnostics"][0]
        self.assertEqual({k: diagnostic[k] for k in expected}, expected)
        fix, = inspect["diagnostics"][0]["suggestions"]
        self.assertEqual((fix["class"], fix["verified"], fix["text"]), ("review", False, FIX))
        self.assertEqual(fix["revision"], BAD_REVISION)
        a, b = fix["span"]
        self.assertEqual(old.encode()[a:b].decode(), expected["source"]["text"])
        trial = self.cli("try", draft, *SELECT.values(), FIX, "--revision", BAD_REVISION,
                         "--backend", "worker")
        self.assertEqual(trial["snapshot"], inspect["snapshot"])
        args = dict(SELECT, source=old, replacement=FIX, revision=BAD_REVISION)
        v1, v2, stale, unsafe = self.stream("agent", [
            frame("try", args, 1), frame("try", args),
            frame("try", dict(args, revision=digest(repaired))),
            frame("try", dict(args, replacement=FIX + "\nend")),
        ])
        self.assertEqual([x["id"] for x in (v1, v2, stale, unsafe)], [42] * 4)
        self.assertEqual((stale["exitCode"], stale["error"]["code"]), (2, "edit.conflict"))
        self.assertEqual((unsafe["exitCode"], unsafe["error"]["code"]), (2, "edit.unsafe"))
        for reply in (trial, v1, v2):
            r = reply["result"]
            self.assertIs(r["applied"], False)
            self.assertIs(r["verified"], True)
            self.assertEqual(r["source"], repaired)
            self.assertEqual(r["revision"], BAD_REVISION)
            self.assertIsNone(r["axiomDelta"])
            self.assertIsNone(r["dependencyDelta"])
            self.assertEqual(r["before"]["state"], "rejected")
            self.assertEqual(r["after"]["revision"], digest(repaired))
            self.assertIs(r["after"]["statementPreserved"], True)
            self.assertIs(r["after"]["audit"]["audited"], True)
        self.assertEqual(draft.read_text(), old)
        self.cli("try", draft, *SELECT.values(), FIX, "--revision", digest(repaired), exit_code=2)
        print("A01 repair", digest(old), digest(repaired))

    def test_draft(self):
        source = HOLE.replace("by hbc", "by ?last").replace("?first", "?first -- λ").replace("\n", "\r\n")
        self.main.write_bytes(source.encode())
        args = dict(SELECT, step="?first", source=source, revision=digest(source), replacement=FIX)
        draft = self.cli("try", self.main, "strict_bound", "?first", FIX, "--revision",
                         args["revision"], "--draft")
        ordinary, isolated = self.stream("editor", [frame("try", args), frame("try", dict(args, draft=True))])
        self.assertEqual((ordinary["exitCode"], isolated["exitCode"]), (1, 0))
        self.assertIsNone(ordinary["result"]["stepAudit"])
        for reply in (ordinary, isolated, draft):
            self.assertEqual(reply["snapshot"], draft["snapshot"])
            r = reply["result"]
            self.assertFalse(r["applied"] or r["verified"] or r["after"]["verified"])
            self.assertEqual(r["state"], "incomplete")
            self.assertEqual(r["source"], source.replace("?first", "hab"))
            self.assertEqual(len(r["after"]["obligations"]), 1)
            self.assertEqual(len(r["obligationDelta"]["removed"]), 1)
            self.assertEqual(r["obligationDelta"]["added"], [])
            if reply is not ordinary:
                self.assertIs(r["stepAudit"]["verified"], True)
                self.assertIs(r["stepAudit"]["report"]["audit"]["audited"], True)

    def test_baselines(self):
        shadow = ("theorem zero_mul\nlet x : ℕ\nshow x = 0\nproof\nby ?prior\nend\n\n"
                  "theorem fixed\nlet x : ℕ\nshow 0 * x = 0\nproof\nby ?selected\nend\n")
        definition = "define next(x : ℕ) : ℕ = x + 1\n"
        different = definition.replace("x + 1", "1 + x")
        packets = [
            frame("compare", {"source": different, "against": definition}),
            frame("compare", {"source": definition, "against": definition}),
            frame("try", {"source": shadow, "revision": digest(shadow), "step": "?selected",
                          "declaration": "fixed", "replacement": "by zero_mul x", "draft": True}),
        ]
        changed, same, unsafe = self.stream("editor", packets)
        self.assertEqual([r["exitCode"] for r in (changed, same, unsafe)], [1, 0, 1])
        a, b = changed["result"], same["result"]
        self.assertEqual(a["first"]["result"]["status"], "accepted")
        self.assertIs(a["verified"], False)
        self.assertIs(a["definitionsPreserved"], False)
        self.assertEqual(a["comparison"]["differences"][0]["code"], "definition.changed")
        self.assertTrue(b["verified"] and b["statementPreserved"] and b["definitionsPreserved"])
        for r in (a, b):
            self.assertEqual(r["baselineRevision"], digest(definition))
            ids = [s["request"]["id"] for s in (
                r["comparison"]["expected"], r["baseline"]["original"], r["baseline"]["resolved"],
                r["first"], r["second"], r["comparison"]["actual"],
            )]
            self.assertEqual(ids, sorted(set(ids)))
        # Removing a prior unfinished theorem cannot change the selected
        # reason into a library application with the same spelling.
        self.assertIs(unsafe["result"]["verified"], False)
        self.assertIsNone(unsafe["result"]["stepAudit"])
        self.assertIsNone(unsafe["result"]["after"]["statementPreserved"])
        print("A01 changed definition and protected-name draft rejected")

    def test_semantics(self):
        self.main.write_text(BOUND)
        lean = EXAMPLES / "strict_bound.lean"
        checked = self.cli("verify", self.main, "--against", lean, "--expand", "strict_bound",
                           "--backend", "worker", "--lean-search", "strict_bound")
        baseline = checked["result"]
        self.assertIs(baseline["statementPreserved"], True)
        self.assertTrue(baseline["lean"]["search"]["strict_bound"])
        self.assertTrue(baseline["lean"]["expansions"]["strict_bound"])
        self.assertEqual(baseline["lean"]["unapproved"], {"strict_bound": []})
        changed = BOUND.replace("a ≤ b", "a < b")
        rows = [
            frame("verify", {"source": BOUND}),
            frame("compare", {"source": changed, "against": BOUND}),
            frame("verify", {"source": HOLE}),
            frame("verify", {"source": MISTAKE}),
        ]
        for link in ("agent", "editor"):
            replies = self.stream(link, rows)
            self.assertEqual([r["exitCode"] for r in replies], [0, 1, 1, 1])
            self.assertEqual([r["result"]["verified"] for r in replies], [True, False, False, False])
            self.assertEqual(replies[0]["snapshot"], checked["snapshot"])
            self.assertEqual(replies[1]["result"]["first"]["result"]["status"], "accepted")
            self.assertIs(replies[1]["result"]["statementPreserved"], False)
            self.assertEqual([r["diagnostics"][0]["code"] for r in replies[1:]],
                             ["claim.changed", "proof.hole", "proof.reason_type_mismatch"])
        for source, reply in zip((BOUND, changed, HOLE, MISTAKE), replies, strict=True):
            self.main.write_text(source)
            params = ("--against", EXAMPLES / "strict_bound.lath") if source == changed else ()
            cli = self.cli(reply["command"], self.main, *params, exit_code=reply["exitCode"])
            self.assertEqual(cli["snapshot"], reply["snapshot"])
            self.assertEqual(cli["result"]["state"], reply["result"]["state"])
        for path, original, name in [
            (EXAMPLES / "strict_bound.lath", lean, "strict_bound"),
            (EXAMPLES / "semantic/larger.lath", EXAMPLES / "larger.lean", "larger"),
        ]:
            r = self.cli("verify", path, "--against", original)["result"]
            self.assertIs(r["statementPreserved"], True)
            self.assertIs(r["verified"], True)
            self.assertEqual(r["axiomDelta"], {name: {"added": [], "removed": []}})
            self.assertEqual(r["first"]["result"]["declarations"], r["second"]["result"]["declarations"])
        # A timeout is distinct from an invalid manuscript or a successful query.
        failed, ok = self.stream("editor", [rows[0], frame("ir", {"source": BOUND})],
                                 "--timeout", "0.000001")
        self.assertEqual((failed["exitCode"], ok["exitCode"]), (3, 0))
        self.assertEqual(failed["snapshot"], ok["snapshot"])
        self.assertIs(ok["result"]["verified"], False)

    def test_schema(self):
        definitions = json.loads(SCHEMA.read_text(), object_pairs_hook=unique)["$defs"]
        for kind, required in [
            ("response", KEYS), ("request", {"id", "version", "method", "params"}),
            ("step", {"declaration", "step"}), ("common", {"source"}),
            ("suggestion", {"revision", "span", "text", "class", "verified"}),
            ("diagnostic", {"code", "category", "severity", "message", "file",
                            "span", "related", "suggestions"}),
        ]:
            self.assertCountEqual(definitions[kind]["required"], required)
        for kind in ("response", "request", "diagnostic", "suggestion"):
            self.assertIs(definitions[kind]["additionalProperties"], False)
        self.assertEqual(definitions["response"]["properties"]["exitCode"]["enum"], [0, 1, 2, 3])
        self.assertIs(definitions["suggestion"]["properties"]["verified"]["const"], False)
        self.assertEqual(definitions["common"]["properties"]["budget"]["maximum"], 4096)
        doc = (ROOT / "docs/specification/service.md").read_text()
        examples = [json.loads(s, object_pairs_hook=unique) for s in
                    doc.split("```json\n", 1)[1].split("```", 1)[0].splitlines()]
        good, checked, missing = self.stream("serve", examples, "--protocol", "2")
        self.assertEqual((good["exitCode"], checked["exitCode"], missing["exitCode"]), (0, 0, 2))
        self.assertIs(good["result"]["verified"], False)
        self.assertTrue(good["result"]["candidates"])
        self.assertIs(checked["result"]["verified"], True)
        proof = checked["result"]
        for field in ("baseline", "completion", "first", "second", "audit"):
            with self.assertRaises(AssertionError):
                self.checked({key: value for key, value in proof.items() if key != field})
        first = proof["first"]
        for field in ("closure", "declarations", "axioms", "unapproved", "auxiliaryEvidence"):
            partial = {key: value for key, value in first["result"].items() if key != field}
            with self.assertRaises(AssertionError):
                self.checked(dict(proof, first=dict(first, result=partial)))
        self.assertEqual(missing["error"]["code"], "invalid_params")
        self.assertNotEqual(good["snapshot"], checked["snapshot"])

        # Never issue a v2 snapshot without a nonempty revision inventory,
        # even when another precondition also fails.
        (self.root / "lath.toml").write_text(MANIFEST)
        build = execute(["build", self.root, "--lock"])
        self.assertEqual(build.returncode, 0, build.stdout[:350])
        for flags, code in (((), "package.empty"), (("--snapshot", "0" * 64), "edit.conflict")):
            empty = self.cli("lint", self.root, *flags, exit_code=2)
            self.assertEqual(empty["error"]["code"], code)
            self.assertIsNone(empty["snapshot"])
            self.assertIsNone(empty["revisions"])
            self.assertEqual(empty["identityReason"], empty["error"]["message"])
        self.main.write_text(BOUND)
        stale = self.cli("lint", self.root, "--snapshot", "0" * 64, exit_code=2)
        self.assertEqual(stale["error"]["code"], "edit.conflict")
        self.assertEqual(stale["revisions"], {self.main.name: digest(BOUND)})
        self.assertIsNone(stale["identityReason"])

    def test_rust_controls(self):
        expected = {
            "packages::input::tests::binds_unit_bytes_and_explicit_budget",
            "reading_tests::explicit_export_keeps_written_applications",
            "service::tests::revoked_worker_discards_evidence_and_recovers",
            "service::ci::tests::every_stage_is_mandatory",
            "service::actions::prove::tests::unreviewed_head_has_no_spelling",
            "service::actions::simplify::tests::prefixes_preserve_the_goal_and_scope",
            "service::actions::simplify::tests::calculation_joins_the_two_directions",
            "service::actions::simplify::tests::retain_the_domain_of_numeric_identities",
            "service::actions::tests::search_requires_complete_evidence",
            "service::choices::tests::equal_statements_are_distinct_scoped_choices",
            "service::choices::tests::partial_candidate_never_falls_back_to_complete_one",
            "service::choices::tests::since_reports_its_leaves_and_the_failed_sign",
            "service::actions::tests::live_candidates_and_conversions",
            "service::assess::tests::missing_inputs",
            "service::assess::tests::unresolved_obligations",
            "service::assess::tests::checked_evidence",
            "service::article::tests::isolated_references_and_claims",
            "service::article::tests::isolated_manuscripts_cannot_publish_or_import",
            "service::article::tests::output_never_replaces_or_follows_links",
            "service::article::tests::protects_locked_dependencies_and_declared_inputs",
            "service::setup::tests::invalid_invocations",
            "service::setup::tests::metadata_identity",
            "service::setup::tests::complete_build_evidence",
            "service::testing::comparison::tests::inventory_requires_exact_maps",
            "service::testing::comparison::tests::mutations_require_typed_differences",
            "service::testing::comparison::tests::regression_keeps_exact_failure_ranges",
            "service::testing::controls::tests::invalid_controls",
            "service::testing::controls::tests::precise_rejections",
            "service::testing::controls::tests::independent_measurements",
            "service::testing::controls::tests::missing_conversion_evidence",
            "service::testing::sampling::tests::strict_cases",
            "service::testing::sampling::tests::independent_samples",
            "service::testing::sampling::tests::witness_scope",
            "service::testing::sampling::tests::checked_samples",
            "service::testing::inventory::tests::digest_preserves_authored_names",
            "service::testing::inventory::tests::reject_incomplete_results",
            "service::repair::tests::explicit_revision_and_read_only_streams",
            "service::repair::tests::cancellation_precedes_file_access",
            "service::repair::tests::preserves_unrelated_bytes",
            "service::repair::tests::verified_trial_is_bound_to_its_evidence",
            "service::wire::tests::strict_requests",
            "service::cli::tests::compatibility_flags",
            "service::diagnostics::tests::exit_classes",
            "service::select::tests::unique_local_selectors_and_open_context",
            "service::compare::tests::absent_audit_is_not_an_empty_delta",
            "service::compare::tests::declaration_visibility_and_order_are_semantic",
            "service::format::tests::aliases_and_rebased_arguments_keep_obligations",
            "service::format::tests::rejects_changed_relations_reasons_and_trivia",
            "service::format::tests::refuses_ambiguous_methods_and_missing_audits",
            "service::format::tests::open_goals_get_no_proof_credit",
            "service::format::tests::open_claims_reject_unrelated_failures",
            "service::lsp::rpc::tests::byte_lengths_and_recovery",
            "service::lsp::text::tests::logical_units_never_open_paths",
            "service::lsp::text::tests::utf16_roundtrip_and_atomic_changes",
            "service::lsp::views::tests::source_backed_goal_and_highlighting",
            "service::lsp::tests::cancellation_is_local_to_one_job",
            "service::lsp::tests::late_replies_even_after_identical_reopen",
            "service::lsp::tests::proof_menu_and_retired_edit",
            "service::lsp::tests::unversioned_change_retires_current_work",
            "service::trial::tests::one_line_keeps_unrelated_bytes",
            "service::trial::tests::isolated_draft_preserves_the_other_goal",
        }
        p = subprocess.run(["cargo", "test", "--locked", "--offline", "--lib", "--release",
                            "--features", "qualification", "--", "service::", "packages::input::tests::",
                            "reading_tests::explicit_export_keeps_written_applications",
                            "--test-threads=1", "--show-output"],
                           cwd=ROOT, capture_output=True, text=True, timeout=900)
        self.assertEqual(p.returncode, 0, p.stderr[-1200:] + p.stdout[-1200:])
        names = re.findall(r"^test (\S+) \.\.\. ok$", p.stdout, re.MULTILINE)
        self.assertCountEqual(names, expected)
        self.assertIn(f"{len(names)} passed; 0 failed; 0 ignored;", p.stdout)
        print("A01 controls", *names)

    def test_guides(self):
        reasons = (ROOT / "docs/reasons.md").read_text()
        completion = (ROOT / "docs/completion.md").read_text()
        join = reasons.split("```text\n", 1)[1].split("```", 1)[0]
        increase, = [s.split("```", 1)[0] for s in completion.split("```text\n")[1:]
                     if s.startswith("theorem increase\n")]
        written = json.loads(reasons.split("```json\n", 1)[1].split("```", 1)[0], object_pairs_hook=unique)
        old = inspect_step(join, "joinBounds", "?join", search=True)
        self.assertEqual(old["candidates"][0], written)
        self.main.write_text(join)
        candidate = self.cli("search", self.main, "joinBounds", "?join")["result"]["candidates"][0]
        written["evidenceNames"] = written.pop("evidence")
        self.assertEqual({k: candidate[k] for k in written}, written)
        self.assertFalse(candidate["missing"])
        trial = self.cli("try", self.main, "joinBounds", "s1", "x < z  by transitivity")
        self.assertIs(trial["result"]["verified"], True)
        self.assertIs(trial["result"]["applied"], False)
        partial = join.replace("  assume upper : y < z\n", "")
        for source, name, reason, missing in [
            (partial, "joinBounds", "lt_of_le_of_lt lower ?p2", "y < z"),
            (increase, "increase", "lt_add_of_pos_right x ?p1", "0 < y"),
        ]:
            self.main.write_text(source)
            result = self.cli("search", self.main, name, "s1")["result"]
            choice, = [c for c in result["candidates"] if c["reference"] == reason]
            self.assertEqual(choice["remaining"], [missing])
            self.assertEqual(len(choice["missing"]), 1)
            self.assertIs(choice["verified"], False)
        failed = self.cli("verify", self.main, exit_code=1)
        self.assertEqual(failed["diagnostics"][0]["code"], "derive.unresolved")
        self.assertIs(failed["result"]["verified"], False)
        larger = EXAMPLES / "semantic/larger.lath"
        self.cli("inspect", larger, "larger", "s1")
        search = self.cli("search", larger, "larger", "s1", "--budget", "512")
        self.assertEqual(search["result"]["completion"]["budget"], 512)
        failed = self.cli("verify", larger, "--budget", "0", exit_code=1)
        self.assertEqual(failed["diagnostics"][0]["code"], "derive.exhausted")
        self.assertIs(failed["result"]["verified"], False)
        print("A01 unresolved, exhausted and completed premise controls")

    def test_branch_views(self):
        for name, step, premise, absent in (
            ("split_bound", "s1", "hlt", "heq"),
            ("split_bound", "s3", "heq", "hlt"),
            ("step_bound", "s2", "ih", "hlt"),
        ):
            path = EXAMPLES / f"{name}.lath"
            actual = self.cli("inspect", path, name, step)["result"]
            self.assertIn(premise, actual["assumptions"])
            self.assertNotIn(absent, actual["assumptions"])
            self.assertIs(actual["verified"], False)
        for name in ("split_bound", "step_bound", "larger"):
            reply = self.cli("verify", EXAMPLES / f"{name}.lath")
            self.assertIs(reply["result"]["verified"], True)
            self.assertIs(reply["result"]["audit"]["audited"], True)
        ordinary, limited, lean = [
            self.cli("ir", *args) for args in [
                (EXAMPLES / "successor.lath",),
                (EXAMPLES / "successor.lath", "--budget", "0"),
                (EXAMPLES / "successor.lean",),
            ]
        ]
        for reply in (ordinary, limited, lean):
            self.assertIs(reply["result"]["verified"], False)
        self.assertEqual(ordinary["result"]["mir"], limited["result"]["mir"])
        self.assertNotEqual(ordinary["snapshot"], limited["snapshot"])
        self.assertTrue(lean["result"]["declarations"])
        source = (EXAMPLES / "successor.lean").read_text()
        params = {"source": source, "unit": "successor.lean"}
        for client in ("editor", "agent", "serve"):
            inferred, explicit, wrong = self.stream(client, [
                frame("ir", params), frame("ir", dict(params, lean=True)),
                frame("ir", dict(params, lean=False)),
            ])
            self.assertEqual(dict(inferred, id=None), lean)
            self.assertEqual(explicit, inferred)
            self.assertEqual(wrong["exitCode"], 2)
            self.assertEqual(wrong["error"]["code"], "syntax.unsupported")

    def test_python_oracle(self):
        old = MISTAKE.replace("  calculation\n", "  calc\n")
        repaired = BOUND.replace("  calculation\n", "  calc\n")
        packets = transcript() + [
            frame("inspect", dict(SELECT, source=old), 1),
            frame("try", dict(SELECT, source=old, replacement=FIX, revision=BAD_REVISION), 1),
            frame("verify", {"source": repaired, "against": BOUND}, 1),
            frame("ir", {"source": LARGER}, 1),
            frame("roundtrip", {"source": BOUND}, 1),
        ]
        self.main.write_text(old)
        with LeanWorker(timeout=180) as worker:
            responses = [respond(worker, encode(req)) for req in packets]
            for reply, req in zip(responses, packets, strict=True):
                self.assertEqual(reply["id"], req["id"])
                self.assertNotIn("error", reply, req["method"])
            caps, search, verify, inspect, trial, comparison, graph, cycle = [r["result"] for r in responses]
            self.assertEqual(set(caps["methods"]), {r["method"] for r in packets})
            self.assertEqual(search["candidates"][0]["reference"], "add_comm x y")
            self.assertIs(verify["verified"], True)
            self.assertEqual(inspect["diagnostics"][0]["suggestion"]["replaceStepWith"], FIX)
            self.assertEqual(trial["source"], repaired)
            self.assertIs(trial["verified"], True)
            self.assertIs(trial["applied"], False)
            self.assertIsNone(trial["axiomDelta"])
            self.assertIs(comparison["verified"], True)
            self.assertIs(comparison["statementPreserved"], True)
            self.assertEqual(graph["version"], 1)
            self.assertIs(graph["verified"], False)
            self.assertIs(cycle["verified"], True)
            self.assertEqual(self.main.read_text(), old)
            written = edit(self.main, "strict_bound", "s1", FIX, expected=BAD_REVISION,
                           apply=True, backend=worker)
            self.assertIs(written["verified"], True)
            self.assertIs(written["applied"], True)
            self.assertEqual(self.main.read_bytes(), repaired.encode())
        print("A01 Python v1 reference", *[r["method"] for r in packets])
    def test_public(self):
        def preview(command, path, *options):
            source = path.read_bytes()
            reply = self.cli(command, path, *options)
            self.assertEqual(path.read_bytes(), source)
            self.assertEqual(reply["diagnostics"], [])
            self.assertEqual(reply["revisions"], {path.name: sha256(source).hexdigest()})
            result = reply["result"]
            self.assertEqual(result["state"], "preview")
            self.assertIs(result["verified"], False)
            self.assertEqual(result["revision"], reply["revisions"][path.name])
            self.assertEqual(result["diagnostics"], [])
            return result["text"]

        for file, fragments in (
            ("semantic/larger.lath", ("theorem «larger»", "refine ⟨(«x» + (1 : ℝ)), ?_⟩",
                                      "_root_.lt_add_of_pos_right «x» _root_.zero_lt_one")),
            ("strict_bound.lath", ("theorem «strict_bound»", "«a» ≤ «b» := «hab»",
                                   "_ < «c» := «hbc»")),
            ("semantic/methods.lath", ("noncomputable def «nextValue»",
                                       "theorem «next_below_limit»",
                                       "_root_.congr (_root_.congrArg _root_.Add.add «sameInput») rfl",
                                       "_root_.Eq.symm «totalValue»",
                                       "_root_.lt_of_le_of_lt «upperBound» «margin»")),
        ):
            path = EXAMPLES / file
            text = preview("to-lean", path)
            self.assertTrue(text.startswith("import Mathlib.Data.Real.Basic\n"))
            positions = [text.index(fragment) for fragment in fragments]
            self.assertEqual(positions, sorted(positions))
            plain = execute(["to-lean", path])
            self.assertEqual((plain.returncode, plain.stderr, plain.stdout), (0, b"", text.encode()))

        guided_file = EXAMPLES / "semantic/larger.lath"
        for path, name, step, goal, reference, term in (
            (EXAMPLES / "strict_bound.lath", "strict_bound", "s1", "a ≤ b", None, "«hab»"),
            (EXAMPLES / "larger.lath", "larger", "s1", "x < x + 1", "lt_add_one x",
             "_root_.lt_add_one «x»"),
            (guided_file, "larger", "s1", "x < x + 1", "lt_add_of_pos_right x zero_lt_one",
             "_root_.lt_add_of_pos_right «x» _root_.zero_lt_one"),
            (EXAMPLES / "semantic/methods.lath", "next_below_limit", "s4", "total < limit",
             "lt_of_le_of_lt upperBound margin", "_root_.lt_of_le_of_lt «upperBound» «margin»"),
        ):
            search = reference is not None
            source = path.read_text()
            expected = inspect_step(source, name, step, search=search)
            reply = self.cli("search" if search else "inspect", path, name, step)
            self.assertEqual(reply["diagnostics"], [])
            self.assertEqual(reply["revisions"], {path.name: digest(source)})
            view = reply["result"]
            self.assertIs(view["verified"], False)
            for key in ("revision", "declaration", "step", "goal", "variables", "assumptions", "witnesses"):
                self.assertEqual(view[key], expected[key], (path, key))
            self.assertEqual(view["goal"], goal)
            completion = view["completion"]
            self.assertEqual(completion["term"], term)
            if not search:
                start, end = view["origin"]
                self.assertEqual((view["line"], view["reason"], source.encode()[start:end]),
                                 (8, "hab", b"hab"))
                continue
            self.assertEqual(completion["status"], "found")
            self.assertTrue(0 < completion["work"] <= completion["budget"])
            candidate = view["candidates"][0]
            self.assertEqual(candidate["reference"], reference)
            self.assertEqual(expected["candidates"][0]["reference"], reference)
            self.assertIs(candidate["verified"], False)
            self.assertEqual((candidate["remaining"], candidate["missing"]), ([], []))
            self.assertEqual(candidate["term"], term)
            trace = candidate["trace"]
            self.assertEqual(trace["goal"], view["typedGoal"])
            self.assertEqual(trace["links"][trace["root"]]["term"], term)
            if path == guided_file:
                guided, identity = view, reply["snapshot"]
                self.assertEqual(candidate["evidence"], [view["stepId"]])
                self.assertEqual(candidate["prerequisites"], [view["requirements"][0]["goal"]])
            else:
                ids = candidate["evidence"]
                self.assertEqual(len(ids), 2 if name == "next_below_limit" else 0)
                self.assertEqual(candidate["prerequisites"], [view["premises"][key] for key in ids])

        ir = self.cli("ir", guided_file)
        self.assertEqual(ir["diagnostics"], [])
        self.assertEqual(ir["snapshot"], identity)
        report = ir["result"]
        self.assertEqual(report["revision"], guided["revision"])
        self.assertIs(report["complete"], True)
        self.assertIs(report["verified"], False)
        mir = report["mir"]
        self.assertEqual((mir["format"], mir["version"]), ("lath.mir", 2))
        self.assertIs(mir["verified"], False)
        self.assertEqual([(n["name"], n["type"]) for n in mir["nodes"] if n["kind"] == "binder"],
                         [("x", "ℝ"), ("y", "ℝ")])
        self.assertEqual([n["form"] for n in mir["nodes"] if n["kind"] == "step"],
                         ["take", "choose", "since"])
        self.assertEqual(report["obligations"], guided["requirements"])
        self.assertEqual([(row["step"], row["name"], row["goal"]) for row in report["obligations"]],
                         [(guided["stepId"], "premise", ["<", "Prop", ["number", "ℝ", "0"],
                                                           ["number", "ℝ", "1"]]),
                          (guided["stepId"], "since", guided["typedGoal"])])

        self.main.write_bytes(MISTAKE.encode())
        draft = self.cli("inspect", self.main, *SELECT.values())
        self.assertEqual(draft["result"]["revision"], digest(MISTAKE))
        self.assertIn("proof.reason_type_mismatch", [d["code"] for d in draft["diagnostics"]])
        # Only the explicit, revision-bound CLI can commit the verified repair.
        stale = self.cli("apply", self.main, *SELECT.values(), FIX, "--revision",
                         digest(BOUND), exit_code=2)
        self.assertEqual(stale["error"]["code"], "edit.conflict")
        published = execute(["apply", self.main, *SELECT.values(), FIX, "--revision",
                             draft["result"]["revision"], "--json"])
        self.assertEqual((published.returncode, published.stderr), (0, b""), published.stdout[:300])
        reply = json.loads(published.stdout, object_pairs_hook=unique)
        self.envelope(reply)
        self.assertEqual((reply["command"], reply["snapshot"]), ("apply", draft["snapshot"]))
        self.assertIs(reply["result"]["verified"], True)
        self.assertIs(reply["result"]["applied"], True)
        self.assertEqual(self.main.read_bytes(), BOUND.encode())
        for path in (EXAMPLES / "semantic/methods.lath",
                     ROOT / "benchmarks/fixtures/explicit/successor.lath"):
            before = path.read_bytes()
            formatted = self.cli("format", path)
            report = formatted["result"]
            self.assertEqual((report["state"], report["verified"]), ("formatted", False))
            self.assertEqual((report["revision"], report["formattedRevision"]),
                             (digest(before.decode()), digest(report["text"])))
            self.assertIs(report["changed"], report["text"].encode() != before)
            evidence = report["evidence"]
            for field in ("structure", "obligations", "comments", "prose", "lineEndings", "idempotent"):
                self.assertIs(evidence[field], True)
            proof, = evidence["proofs"]
            self.assertEqual((proof["state"], proof["verified"]), ("verified", True))
            for field in ("typed", "core", "audit"):
                self.assertIs(proof[field], True)
            self.assertRegex(proof["before"], "^[0-9a-f]{64}$")
            self.assertEqual(proof["before"], proof["after"])
            plain = execute(["format", path])
            self.assertEqual((plain.returncode, plain.stderr, plain.stdout), (0, b"", report["text"].encode()))
            check = self.cli("format", path, "--check", exit_code=int(report["changed"]))
            self.assertEqual(check["snapshot"], formatted["snapshot"])
            self.assertEqual(check["result"]["evidence"], evidence)
            self.assertEqual([d["code"] for d in check["diagnostics"]],
                             ["format.difference"] if report["changed"] else [])
            rejected = self.cli("format", path, "--write", exit_code=2)
            self.assertIsNone(rejected["result"])
            self.assertEqual(rejected["error"]["code"], "invalid_params")
            self.assertEqual(path.read_bytes(), before)

        path = EXAMPLES / "strict_bound.lath"
        before = path.read_bytes()
        rejected = self.cli("verify", path, "--backend", "reference", exit_code=2)
        self.assertEqual(path.read_bytes(), before)
        self.assertIsNone(rejected["result"])
        self.assertEqual(rejected["error"]["code"], "migration.backend")
        self.assertIn("worker", rejected["error"]["message"])
        self.assertEqual([(d["category"], d["code"]) for d in rejected["diagnostics"]],
                         [("migration", "migration.backend")])

        imports = (
            ("larger.lean", (), ["adding one"]),
            ("larger.lean", ("--explicit",), ["Lean lt_add_one x"]),
            ("step_bound.lean", ("--explicit",), ["Lean Nat.zero_le _", "Lean Nat.succ_le_succ ih"]),
            # The real equality is reversed with the very premise supplied to Eq.symm.
            ("semantic/methods.lean", (), [
                "reflexivity", "congruence", "reversing equality totalValue", "transitivity"]),
            ("semantic/methods.lean", ("--explicit",), [
                "Lean rfl", "Lean congr congrArg Add.add sameInput rfl", "Lean Eq.symm totalValue",
                "Lean lt_of_le_of_lt upperBound margin"]),
        )
        for file, args, expected in imports:
            with self.subTest(file=file, options=args):
                text = preview("from-lean", EXAMPLES / file, *args)
                reasons = re.findall(r"\bby[ \t]+(.+)", text)
                self.assertEqual([" ".join(re.sub(r"[()]", " ", r).split()) for r in reasons],
                                 expected)

    def test_roundtrip(self):
        from tests.qualification_explicit import check_inventory, compare_declaration

        previous = {}
        for file, names, options in (
            ("semantic/reasoning.lath", ["square", "expand_square", "ordered", "increase", "binomial"], ()),
            ("strict_bound.lath", ["strict_bound"], ()),
            ("larger.lean", ["larger"], ()),
            ("larger.lean", ["larger"], ("--backend", "worker")),
            ("semantic/methods.lean", ["nextValue", "next_below_limit"], ()),
            ("semantic/methods.lean", ["nextValue", "next_below_limit"], ("--backend", "worker")),
            ("split_bound.lean", ["split_bound"], ()),
            ("step_bound.lean", ["step_bound"], ()),
        ):
            with self.subTest(file=file, options=options):
                path = EXAMPLES / file
                source = path.read_bytes().decode()
                reply = self.cli("roundtrip", path, *options)
                self.assertEqual(path.read_bytes(), source.encode())
                self.assertEqual(reply["diagnostics"], [])
                self.assertEqual(reply["revisions"], {path.name: digest(source)})
                report = reply["result"]
                self.assertEqual((report["version"], report["language"], report["unit"]),
                                 (1, path.suffix[1:], path.name))
                self.assertEqual((report["source"], report["revision"]), (source, digest(source)))
                self.assertEqual((report["status"], report["class"]), ("converted", "natural"))
                self.assertIs(report["verified"], True)
                self.assertIs(report["converted"], True)
                self.assertIs(report["dependsOnRetainedSource"], False)
                self.assertEqual(report["diagnostics"], [])
                fidelity = report["fidelity"]
                self.assertEqual((fidelity["proofStructure"], fidelity["bytes"], fidelity["comments"]),
                                 ("checked", "archived", "archived"))
                self.assertIs(fidelity["naturalWording"], True)
                reading = report["reading"]
                self.assertEqual((reading["version"], reading["budget"]), (1, 512))
                for view in (reading, report["lowLevel"]):
                    self.assertEqual([d["name"] for d in view["declarations"]], names)
                text = report["reconstructed"]
                self.assertNotIn("by Lean ", text)
                self.assertEqual(report["replay"]["resolution"]["libraryUses"], [])
                checks = [(report["replay"], text)]
                if path.suffix == ".lath":
                    checks.insert(0, (report["original"], source))
                    self.assertEqual(report["original"]["emission"]["code"], report["lean"])
                    imported = report["import"]
                else:
                    self.assertEqual(report["lean"], source)
                    self.assertEqual(report["lath"], text)
                    imported = report["original"]
                self.assertEqual(imported["status"], "imported")
                self.assertIs(imported["submitted"], True)
                self.assertEqual(imported["environment"], report["environment"])
                self.assertEqual(imported["source"], (report.get("presentation") or {}).get("code", report["lean"]))
                self.assertEqual(imported["revision"], digest(imported["source"]))
                original = imported["evidence"]["result"]
                inventory = report["lowLevel"]["inventories"]
                self.assertEqual([d["name"] for d in original["declarations"]], names)
                self.assertEqual(original["status"], "accepted")
                self.assertEqual(original["unapproved"], {name: [] for name in names})
                self.assertEqual(original["axioms"], {name: inventory[name]["axioms"] for name in names})
                for row in inventory.values():
                    self.assertTrue(set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"})
                check_inventory(self, original, inventory)
                for check, manuscript in checks:
                    self.assertIs(check["verified"], True)
                    self.assertEqual(check["state"], "verified")
                    self.assertEqual(check["revision"], digest(manuscript))
                    self.assertEqual(check["baseline"]["revision"], check["revision"])
                    self.assertEqual(check["completion"]["evidence"], "checked")
                    audit = check["audit"]
                    self.assertIs(audit["audited"], True)
                    self.assertIs(audit["comparison"]["corresponds"], True)
                    self.assertEqual(audit["policy"]["additional"], [])
                    for stage in ("original", "resolved"):
                        self.assertEqual(check["baseline"][stage]["result"]["status"], "accepted")
                    self.assertEqual(check["first"]["request"]["params"], check["second"]["request"]["params"])
                    for stage in ("first", "second"):
                        exchange = check[stage]
                        self.assertEqual(exchange["request"]["params"]["code"], check["emission"]["code"])
                        self.assertEqual(exchange["request"]["params"]["closure"], 1)
                        self.assertEqual(audit["inventories"][stage], inventory)
                        actual = exchange["result"]
                        self.assertEqual(actual["status"], "accepted")
                        for key in ("closure", "axioms", "unapproved", "auxiliaries"):
                            self.assertEqual(actual[key], original[key])
                        for key in ("declarations", "auxiliaryEvidence"):
                            self.assertEqual(len(actual[key]), len(original[key]))
                            for expected, observed in zip(original[key], actual[key]):
                                compare_declaration(self, expected, observed)
                exchanges = [imported["evidence"]]
                for check, _ in checks:
                    run = [check["baseline"]["original"], check["baseline"]["resolved"],
                           check["first"], check["second"]]
                    if check is report["original"]:
                        exchanges[:0] = run
                    else:
                        exchanges.extend(run)
                ids = [item["request"]["id"] for item in exchanges]
                self.assertEqual(ids, sorted(set(ids)))
                self.assertTrue(all(item["request"]["params"]["closure"] == 1 for item in exchanges))
                outcome = (reply["snapshot"], report["identity"], text, inventory)
                if options:
                    self.assertEqual(outcome, previous[file])
                else:
                    previous[file] = outcome
