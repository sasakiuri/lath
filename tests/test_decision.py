"""Public rejection controls for decision metadata. No signatures or evidence packets."""

from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tools import decision as d
from tests.test_evaluation_manifest import token


class DecisionTests(TestCase):
    def setUp(self):
        self.tasks, _ = d.roadmap.load()
        self.candidate = token("candidate")
        self.source = "a" * 40

    def test_gate_names_and_producers_match_release_policy(self):
        doc = (d.ROOT / "docs/release/v1.0.0.md").read_text()
        lines = [s.split("|") for s in doc.splitlines() if s.startswith("| G") and s[3].isdigit()]
        expected = {r[1].strip().split()[0]: (r[2].strip().strip(chr(96)),
                    r[3].strip().split(".")[0].replace(",", "")) for r in lines}
        self.assertEqual(len(expected), 15)
        self.assertEqual(d.GATES, expected)

    def test_no_early_closing_and_no_missing_role_pins(self):
        before = d.pending(self.tasks)
        after = d.pending(self.tasks, final=True)
        self.assertNotIn("V01", before)
        self.assertEqual(after, sorted(before + (["V01"] if self.tasks["V01"]["status"] != "Done" else [])))
        self.assertTrue(d.scope(self.tasks))
        with self.assertRaises(ValueError):
            d.roster(b"{}", None)
        if before:
            with self.assertRaisesRegex(ValueError, "Unfinished"):
                d.verify(Path("absent"), self.candidate, self.source, {})

    def test_reviewers_cannot_score_or_implement(self):
        roles = {name: [token(name)] for name in d.ROLES}
        for member in ("scorers", "implementers"):
            for approval in ("auditors", "releaseReviewers"):
                raw = d.encode(dict(roles, **{approval: roles[member]}))
                with self.assertRaisesRegex(ValueError, "own work"):
                    d.roster(raw, d.digest(raw))
        raw = d.encode(roles)
        with self.assertRaises(ValueError):
            d.roster(raw, token("unrelated"))
        self.assertEqual(d.roster(raw, d.digest(raw)), roles)

    def test_reject_incomplete_audit(self):
        trials = {k: token(k) for k in d.TRIALS}
        topics = {k: token(k) for k in d.TOPICS}
        base = dict(candidate=self.candidate, sourceCommit=self.source, trials=trials,
                    topics=topics, recommendation="approve", findings=[])
        issue = dict(finding=token("finding"), resolution=token("reference"), status="open")
        for change in (dict(recommendation="hold"), dict(topics={}), dict(findings=[issue]),
                       dict(trials=dict(trials, C03=token("replaced"))), dict(candidate=token("other"))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                d.audit(dict(base, **change), self.candidate, self.source, trials)

    def test_reject_partial_mixed_and_unknown_gates(self):
        # Only structural checks. No supporting object, key or signer exists.
        cases = {}
        for key, (name, producers) in d.GATES.items():
            cases[key] = dict(gate=key, entry=name, candidate=self.candidate, sourceCommit=self.source,
                              commands={k: self.tasks[k]["verify"] for k in producers.split()},
                              runner=token("runner"), environment=token("env"), reviewer=token("reviewer"),
                              inputs={"probe": token("input")}, outputs={"probe": token(key)},
                              started="2025-01-01T00:00:00.000000+00:00",
                              finished="2025-01-01T00:00:01.000000+00:00", verdict="passed", openIssues=[])
        self.assertEqual(len(d.gates(cases, self.candidate, self.source, self.tasks)), 16)
        for key in cases:
            missing = dict(cases)
            del missing[key]
            with self.assertRaises(ValueError):
                d.gates(missing, self.candidate, self.source, self.tasks)
            for change in (dict(sourceCommit="b" * 40), dict(candidate=token("other")), dict(gate="G00"),
                           dict(verdict="unknown"), dict(verdict="failed"), dict(openIssues=["unresolved"]),
                           dict(inputs={}), dict(outputs={"empty": d.digest(b"")}), dict(commands={}),
                           dict(finished="2024-01-01T00:00:01.000000+00:00")):
                broken = deepcopy(cases)
                broken[key].update(change)
                with self.subTest(key=key, change=change), self.assertRaises(ValueError):
                    d.gates(broken, self.candidate, self.source, self.tasks)

    def test_no_aliases_in_object_store(self):
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            raw = folder / "data"
            raw.write_bytes(b"public control")
            self.assertEqual(d.private_file(folder, "data"), raw)
            (folder / "alias").symlink_to(raw)
            with self.assertRaises(ValueError):
                d.private_file(folder, "alias")
            (folder / "duplicate").hardlink_to(raw)
            with self.assertRaises(ValueError):
                d.private_file(folder, "data")
