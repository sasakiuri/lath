"""U02. Compare both lint views with an independent public diagnostic inventory."""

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
FIXTURES = ROOT / "tests/lint"
CONTRACT = ROOT / "docs/specification/toolchain.md"
WARNINGS = (FIXTURES / "Warnings.lath").read_bytes()
CLEAN = (FIXTURES / "Clean.lath").read_bytes()
ERRORS = (FIXTURES / "Errors.lath").read_bytes()


def span(source, text, prefix=""):
    """Select one expected occurrence in the original bytes, never in rendered text."""
    match = (prefix + text).encode()
    if source.count(match) != 1:
        raise AssertionError(f"Expected one {match!r}")
    start = source.index(match) + len(prefix.encode())
    return [start, start + len(text.encode())]


def warnings(source):
    # Use surrounding text to distinguish identical spellings in prose and proofs.
    notation = span(source, "<=", "assume bound : x ")
    application = span(source, "Lean Eq.symm reversed")
    return {
        "lint.shorthand": (span(source, "calc", "show x ≤ y\r\nproof\r\n  "), "review"),
        "lint.notation": (notation, "review"),
        "lint.mixed_notation": (notation, "review"),
        "lint.unused_variable": (span(source, "n", "let m, "), "none"),
        "lint.unused_assumption": (span(source, "extra", "assume "), "none"),
        "lint.duplicate_assumption": (span(source, "extra", "assume "), "none"),
        "lint.redundant_step": (span(source, "= x  by reflexivity"), "none"),
        "lint.automation": (span(source, "automatic reasoning"), "none"),
        "lint.vacuity": (span(source, "both", "lemma "), "none"),
        "lint.procedural": (application, "review"),
        "lint.library_names": (application, "review"),
    }


ADVICE = warnings(WARNINGS.replace(b"\n", b"\r\n"))
MANDATORY = {
    "scope.duplicate": span(ERRORS, "define one : ℕ = 2\n"),
    "scope.capture": span(ERRORS, "x", "have "),
    "proof.hole": span(ERRORS, "?missing"),
    "proof.incomplete_dependency": span(ERRORS, "early", "by "),
    "proof.reason_type_mismatch": span(ERRORS, "weak", "by "),
    "axiom.unapproved": span(ERRORS, "axiom unpaid\n  show ∀ x : ℕ, x = x\nend\n"),
}
LINK_ERRORS = {"module.capture", "module.cycle", "package.cycle"}


def digest(data):
    return sha256(data).hexdigest()


def levels(overrides):
    return MANIFEST + "[lint.levels]\n" + "".join(
        f'"{code}" = "{value}"\n' for code, value in sorted(overrides.items())
    )


def signature(issue):
    return (issue["file"], issue["span"], issue["code"], issue["severity"], issue["fixClass"])


class LintTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.main = self.root / "Main.lath"
        self.manifest = self.root / "lath.toml"
        self.lock = self.root / "lath.lock"

    def command(self, args, status=0, *, env=None, data=b"", setup=False):
        before = snapshot(self.root)
        proc = subprocess.run([BINARY, *args], input=data, cwd=ROOT, capture_output=True,
                              timeout=900, env=env)
        if not setup:
            self.assertEqual(snapshot(self.root), before, f"Write during {args!r}")
        self.assertEqual(proc.stderr, b"")
        self.assertEqual(proc.returncode, status, (args, proc.stdout[:1800]))
        return proc.stdout

    def relock(self):
        # Only fixture setup can publish a lock. Every lint call is read-only.
        result = self.command(["build", self.root, "--lock"], setup=True)
        report = json.loads(result, object_pairs_hook=unique)
        self.assertIs(report["complete"], True)
        self.assertEqual(report["lockSha256"], digest(self.lock.read_bytes()))

    def lint(self, path, *args, status=0, env=None, human=True):
        command = ["lint", path, *args]
        raw = self.command([*command, "--json"], status, env=env)
        self.assertEqual(len(raw.splitlines()), 1)
        reply = json.loads(raw, object_pairs_hook=unique)
        self.assertEqual((reply["version"], reply["id"], reply["command"], reply["exitCode"]),
                         (2, None, "lint", status))
        if reply["snapshot"] is not None:
            self.assertRegex(reply["snapshot"], r"^[a-f0-9]{64}$")
            self.assertIsNone(reply["identityReason"])
            self.assertTrue(reply["revisions"])
            for unit, revision in reply["revisions"].items():
                self.assertEqual(revision, digest((self.root / unit).read_bytes()))
        else:
            self.assertIsNone(reply["revisions"])
            self.assertTrue(reply["identityReason"])
            self.assertGreaterEqual(status, 2)
        issues = reply["diagnostics"]
        self.assertIsInstance(issues, list)
        order = [(row["file"] or "", row["span"] or [], row["code"]) for row in issues]
        self.assertEqual(order, sorted(order))
        for row in issues:
            self.assertTrue(row["message"])
            self.assertTrue(row["category"])
            self.assertIsInstance(row["related"], list)
            self.assertIsInstance(row["suggestions"], list)
            if row["span"] is not None:
                raw = (self.root / row["file"]).read_bytes()
                a, b = row["span"]
                self.assertTrue(0 <= a <= b <= len(raw))
                raw[:a].decode()
                raw[a:b].decode()
            classes = ["none", "safe", "review", "semantic"]
            effect = max((classes.index(s["class"]) for s in row["suggestions"]), default=0)
            self.assertEqual(row["fixClass"], classes[effect])
            for suggestion in row["suggestions"]:
                self.assertEqual(set(suggestion), {"revision", "span", "text", "class", "verified"})
                self.assertEqual(suggestion["revision"], reply["revisions"][row["file"]])
                start, end = suggestion["span"]
                self.assertTrue(0 <= start < end <= len(raw))
                self.assertIsInstance(suggestion["text"], str)
                self.assertNotEqual(raw[start:end].decode(), suggestion["text"])
                self.assertEqual(suggestion["class"], "review")
                self.assertIs(suggestion["verified"], False)
            if row["code"] not in ADVICE:
                self.assertEqual(row["severity"], "error")
        if status < 2:
            self.assertIsNone(reply["error"])
            self.assertIs(reply["result"]["verified"], False)
            self.assertEqual(reply["result"]["exitCode"], status)
            self.assertEqual(any(i["severity"] == "error" for i in issues), status == 1)
        else:
            self.assertTrue(issues)
            self.assertFalse((reply["result"] or {}).get("verified", False))
        if human:
            lines = self.command(command, status, env=env).decode().splitlines()
            self.assertEqual(lines.pop().split("\t"),
                             ["summary", str(status), str(len(issues)), reply["snapshot"] or "-"])
            self.assertEqual(len(lines), len(issues))
            for line, row in zip(lines, issues):
                start, end = row["span"] or ("-", "-")
                expected = [row["severity"], row["code"], row["fixClass"],
                            str(start), str(end), row["file"] or "-"]
                values = line.split("\t")
                self.assertEqual(values[:-1], expected)
                message = row["message"].replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t")
                self.assertEqual(values[-1], message)
        return reply

    def test_advisories(self):
        part = CONTRACT.read_text().split("## Diagnostic rules\n")[1].split("## Tests and CI")[0]
        ids = re.findall(r"^\| `([a-z_.]+)` \|", part, re.MULTILINE)
        self.assertCountEqual(ids, set(ADVICE) | set(MANDATORY) | LINK_ERRORS)
        source = WARNINGS.replace(b"\n", b"\r\n")
        self.main.write_bytes(source)
        reply = self.lint(self.main)
        self.assertEqual(reply["revisions"], {self.main.name: digest(source)})
        expected = [(self.main.name, bounds, key, "warning", effect)
                    for key, (bounds, effect) in ADVICE.items()]
        self.assertCountEqual([signature(row) for row in reply["diagnostics"]], expected)
        report = reply["result"]["check"]
        self.assertEqual(reply["result"]["lint"]["version"], 1)
        self.assertEqual(reply["result"]["lint"]["levels"], dict.fromkeys(ADVICE, "warning"))
        self.assertIs(report["audit"]["audited"], True)
        self.assertIs(report["audit"]["comparison"]["corresponds"], True)
        self.assertEqual(report["completion"]["evidence"], "checked")
        self.assertEqual(report["audit"]["inventories"]["first"], report["audit"]["inventories"]["second"])
        roots = ["twoLinks", "repeated", "both", "shortProof", "twoApplications"]
        for stage in ("first", "second"):
            result = report[stage]["result"]
            self.assertEqual(result["status"], "accepted")
            self.assertEqual([item["name"] for item in result["declarations"]], roots)
            self.assertEqual(result["unapproved"], dict.fromkeys(roots, []))
            self.assertTrue(result["closure"])
        rows = {item["code"]: item for item in reply["diagnostics"]}
        first = span(source, "Lean Eq.symm reversed")
        second = span(source, "Lean lt_of_le_of_lt lower margin")
        edits = {
            "lint.shorthand": [(ADVICE["lint.shorthand"][0], "calculation")],
            "lint.notation": [(ADVICE["lint.notation"][0], "≤")],
            "lint.mixed_notation": [(ADVICE["lint.notation"][0], "≤")],
            "lint.library_names": [(first, "symmetry"), (second, "transitivity")],
            "lint.procedural": [(first, "symmetry"), (second, "transitivity")],
        }
        for key, proposed in edits.items():
            self.assertEqual([(e["span"], e["text"]) for e in rows[key]["suggestions"]], proposed, key)
        for key, where in (
            ("lint.mixed_notation", span(source, "≤", "show x ")),
            ("lint.duplicate_assumption", span(source, "first", "assume ")),
            ("lint.library_names", second),
            ("lint.procedural", second),
        ):
            self.assertIn((self.main.name, where),
                          [(e["file"], e["span"]) for e in rows[key]["related"]], key)
        # The repeated theorem takes m, n, first, extra. Its body uses the
        # next-to-last proof binder, not the final premise of identical type.
        by_name = {d["name"]: d for d in report["first"]["result"]["declarations"]}
        graph = by_name["repeated"]["bodyExpr"]
        node = graph["root"]
        binder_ids = []
        for _ in range(4):
            binder_ids.append(node)
            self.assertEqual(graph["nodes"][node]["kind"], "lambda")
            node = graph["nodes"][node]["body"]
        self.assertEqual(graph["nodes"][node]["kind"], "bvar")
        self.assertEqual(graph["nodes"][node]["index"], 1)
        for code, name, index in (("lint.unused_variable", "n", 1), ("lint.unused_assumption", "extra", 3)):
            item = rows[code]["evidence"]
            self.assertEqual((item["proofIndex"], item["uses"]), (1, []))
            self.assertEqual((item["core"]["sourceName"], item["core"]["node"]), (name, binder_ids[index]))
        notation = rows["lint.mixed_notation"]["evidence"]
        self.assertEqual(notation["signature"], ["≤", "ℕ", "ℕ", "Prop"])
        self.assertEqual([v[1] for v in notation["occurrences"]], ["<=", "≤", "≤"])
        automatic = rows["lint.automation"]["evidence"]
        self.assertEqual(automatic["inference"], report["derivations"][automatic["trace"]])
        self.assertIn("lt_of_le_of_lt", automatic["term"])
        self.assertGreater(len(automatic["inference"]["links"]), 1)
        checks = reply["result"]["lint"]["extraChecks"]
        for code, kind in (("lint.vacuity", "contradiction"), ("lint.procedural", "replay"),
                           ("lint.library_names", "replay")):
            evidence = rows[code]["evidence"]
            extra = checks[evidence["check"]]
            self.assertEqual((extra["kind"], extra["unit"]), (kind, self.main.name))
            self.assertEqual(extra["revision"], digest(extra["source"].encode()))
            self.assertIs(extra["verified"], True)
            self.assertIs(extra["audit"]["corresponds"], True)
            self.assertEqual(extra["completion"]["evidence"], "checked")
            if kind == "contradiction":
                self.assertEqual(evidence["goal"], ["⊥", "Prop"])
                self.assertTrue(evidence["term"])
                self.assertIn("assume yes : P", extra["source"])
                self.assertIn("assume no : ¬P", extra["source"])
                self.assertTrue(any(e["declaration"] == "both" and e["status"] == "checked"
                                    and e["term"] == evidence["term"] and e["goal"] == evidence["goal"]
                                    for e in extra["completion"]["entries"]))
            else:
                revised = source
                for (a, b), phrase in reversed(edits[code]):
                    revised = revised[:a] + phrase.encode() + revised[b:]
                self.assertEqual(extra["source"].encode(), revised)
                self.assertEqual(extra["declarations"], report["first"]["result"]["declarations"])
                self.assertEqual(extra["auxiliaryEvidence"], report["first"]["result"]["auxiliaryEvidence"])
        self.main.write_bytes(CLEAN)
        clean = self.lint(self.main)
        self.assertEqual(clean["diagnostics"], [])
        self.assertEqual(clean["result"]["check"]["completion"]["evidence"], "checked")
        self.assertNotEqual(clean["snapshot"], reply["snapshot"])
        print("U02 advisory trigger and clean controls", *sorted(ADVICE))

    def test_mandatory(self):
        self.main.write_bytes(ERRORS)
        result = self.lint(self.main, status=1)
        expected = [(self.main.name, bounds, key, "error", "none") for key, bounds in MANDATORY.items()]
        self.assertCountEqual([signature(row) for row in result["diagnostics"]], expected)
        report = result["result"]
        self.assertIs(report["verified"], False)
        rows = {issue["code"]: issue for issue in report["diagnostics"]}
        for key in ("scope.duplicate", "scope.capture"):
            self.assertTrue(rows[key]["related"], key)
        self.assertIn("later → early", rows["proof.incomplete_dependency"]["message"])
        self.assertIn("n = n", rows["proof.hole"]["message"])
        self.assertIn("n : ℕ", rows["proof.hole"]["message"])
        self.assertIn("x < y", rows["proof.reason_type_mismatch"]["message"])
        self.assertIn("x ≤ y", rows["proof.reason_type_mismatch"]["message"])
        hole = rows["proof.hole"]["evidence"]
        self.assertEqual(hole["goal"][:2], ["=", "Prop"])
        self.assertEqual(hole["goal"][2], hole["goal"][3])
        self.assertIn(hole["goal"][2][2], hole["context"])
        self.assertEqual(hole["premises"], {})
        wrong = rows["proof.reason_type_mismatch"]["evidence"]
        self.assertEqual(wrong["expected"][:2], ["<", "Prop"])
        self.assertEqual(wrong["actual"][:2], ["≤", "Prop"])
        self.assertEqual(wrong["expected"][2:], wrong["actual"][2:])
        self.assertEqual(rows["proof.incomplete_dependency"]["evidence"]["dependencyPath"],
                         ["later", "early"])
        self.assertEqual(rows["axiom.unapproved"]["evidence"]["dependencyPath"], ["unpaid"])
        fixed = (ERRORS.decode().replace("define one : ℕ = 2", "define two : ℕ = 2")
                 .replace("have x :", "have prior :").replace("?missing", "reflexivity")
                 .replace("show x < y", "show x ≤ y")
                 .replace("axiom unpaid\n  show ∀ x : ℕ, x = x\nend",
                          "lemma paid\n  show ∀ x : ℕ, x = x\nproof\n  take x\n  by reflexivity\nend"))
        self.main.write_bytes(fixed.encode())
        clean = self.lint(self.main)
        self.assertEqual(clean["diagnostics"], [])
        self.assertEqual(clean["result"]["check"]["completion"]["evidence"], "checked")
        print("U02 mandatory trigger and clean controls", *sorted(MANDATORY))

    def test_configuration(self):
        # A promoted finding fails lint even when the original proof has complete evidence.
        policy = dict.fromkeys(ADVICE, "off")
        policy["lint.notation"] = "error"
        self.manifest.write_text(levels(policy))
        source = WARNINGS.replace(b"\n", b"\r\n")
        self.main.write_bytes(source)
        self.relock()
        result = self.lint(self.main, "--root", self.root, status=1)
        self.assertEqual(result["result"]["lint"]["levels"], policy)
        self.assertEqual([signature(row) for row in result["diagnostics"]],
                         [("Main.lath", ADVICE["lint.notation"][0], "lint.notation", "error", "review")])
        before = result["snapshot"]
        # Disabling every advisory cannot hide a named hole in the edited manuscript.
        self.manifest.write_text(levels(dict.fromkeys(ADVICE, "off")))
        self.relock()
        silent = self.lint(self.main, human=False)
        self.assertEqual(silent["diagnostics"], [])
        self.assertEqual(silent["revisions"], result["revisions"])
        self.assertNotEqual(before, silent["snapshot"])
        source = source.replace(b"by first", b"by ?missing")
        self.main.write_bytes(source)
        blocked = self.lint(self.main, status=1)
        self.assertNotEqual(silent["snapshot"], blocked["snapshot"])
        self.assertEqual([signature(row) for row in blocked["diagnostics"]],
                         [("Main.lath", span(source, "?missing"), "proof.hole", "error", "none")])

    def test_dependencies(self):
        # The two adjacent modules link. Changing the mutable root sources needs no relock.
        self.manifest.write_text(MANIFEST)
        a, b = self.root / "A.lath", self.root / "B.lath"
        a.write_text("define seed : ℕ = 0\n")
        b.write_text("import A\ndefine nextSeed : ℕ = 1\n")
        self.relock()
        clean = self.lint(self.root)
        self.assertEqual(clean["diagnostics"], [])
        self.assertEqual(set(clean["revisions"]), {"A.lath", "B.lath"})
        self.assertEqual(clean["result"]["revision"], clean["snapshot"])
        b.write_text("import A\ndefine seed : ℕ = 1\n")
        captured = self.lint(b, "--root", self.root, status=2)
        self.assertEqual([signature(row) for row in captured["diagnostics"]],
                         [("B.lath", None, "module.capture", "error", "none")])
        b.write_text("import A\ndefine nextSeed : ℕ = 1\n")
        a.write_text("import B\ndefine seed : ℕ = 0\n")
        cycle = self.lint(self.root, status=2)
        self.assertEqual([signature(row) for row in cycle["diagnostics"]],
                         [("A.lath", None, "module.cycle", "error", "none")])
        a.write_text("define seed : ℕ = 0\n")

        # A physical child named Study cannot reintroduce the active Study package.
        package = self.root / "Auxiliary"
        package.mkdir()
        other = package / "lath.toml"
        other.write_text(MANIFEST.replace("Study", "Auxiliary"))
        self.manifest.write_text(MANIFEST + '[dependencies]\nAuxiliary = {path="Auxiliary", version="1.0.0"}\n')
        self.relock()
        normal = self.lint(self.root)
        self.assertEqual(normal["diagnostics"], [])
        self.assertNotEqual(normal["snapshot"], clean["snapshot"])
        # Imported and local names have different lengths in the checked
        # projection. Both suggestions must point into the original file.
        linked = ("import A\ndefine nextSeed : ℕ = A.seed + 1\n"
                  "lemma linkedBound\n  assume tiny : A.seed <= nextSeed\n"
                  "  show A.seed <= nextSeed\nproof\n  by tiny\nend\n").encode()
        b.write_bytes(linked)
        located = self.lint(b, "--budget", "128")
        self.assertEqual(located["revisions"], {"A.lath": digest(a.read_bytes()), "B.lath": digest(linked)})
        ranges = [span(linked, "<=", prefix) for prefix in ("assume tiny : A.seed ", "show A.seed ")]
        self.assertEqual([signature(r) for r in located["diagnostics"]],
                         [("B.lath", bounds, "lint.notation", "warning", "review") for bounds in ranges])
        for bounds, row in zip(ranges, located["diagnostics"]):
            self.assertEqual(row["suggestions"], [{"class": "review", "span": bounds, "text": "≤",
                                                   "revision": digest(linked), "verified": False}])
        # Two independent paths cross the same modules. A repeated spelling
        # in a comment cannot supply an edge or its source location.
        c = self.root / "C.lath"
        statement = "  show ∀ n : ℕ, n = n\n"

        def lemma(name, proof):
            return f"lemma {name}\n{statement}proof\n  {proof}\nend\n"

        axiom = f"axiom extraPremise\n{statement}end\n"
        first = (lemma("early", "take n\n  by ?gap") + axiom).encode()
        second = ("import A\n-- A.early and A.extraPremise\n"
                  + lemma("middle", "by A.early") + lemma("viaAxiom", "by A.extraPremise")).encode()
        last = ("import B\n-- B.middle and B.viaAxiom\n"
                + lemma("finalClaim", "by B.middle") + lemma("usesAxiom", "by B.viaAxiom"))
        last = last.replace("\n", "\r\n").encode()
        a.write_bytes(first)
        b.write_bytes(second)
        c.write_bytes(last)
        blocked = self.lint(c, "--root", self.root, status=1)
        self.assertEqual(blocked["revisions"], {"A.lath": digest(first), "B.lath": digest(second),
                                                 "C.lath": digest(last)})
        issues = blocked["diagnostics"]
        unfinished = "proof.incomplete_dependency"
        denied = "axiom.unapproved"
        self.assertCountEqual([signature(row) for row in issues], [
            ("A.lath", span(first, "?gap"), "proof.hole", "error", "none"),
            ("A.lath", span(first, axiom), denied, "error", "none"),
            ("B.lath", span(second, "A.early", "by "), unfinished, "error", "none"),
            ("B.lath", span(second, "A.extraPremise", "by "), denied, "error", "none"),
            ("C.lath", span(last, "B.middle", "by "), unfinished, "error", "none"),
            ("C.lath", span(last, "B.middle", "by "), unfinished, "error", "none"),
            ("C.lath", span(last, "B.viaAxiom", "by "), denied, "error", "none"),
            ("C.lath", span(last, "B.viaAxiom", "by "), "proof.rejected_dependency", "error", "none"),
        ])
        names = {
            "Study.A.early": ("A.lath", span(first, "early", "lemma ")),
            "Study.A.extraPremise": ("A.lath", span(first, "extraPremise", "axiom ")),
            "Study.B.middle": ("B.lath", span(second, "middle", "lemma ")),
            "Study.B.viaAxiom": ("B.lath", span(second, "viaAxiom", "lemma ")),
        }
        expected = [
            (unfinished, ["Study.B.middle", "Study.A.early"]),
            (unfinished, ["Study.C.finalClaim", "Study.B.middle"]),
            (unfinished, ["Study.C.finalClaim", "Study.B.middle", "Study.A.early"]),
            (denied, ["Study.A.extraPremise"]),
            (denied, ["Study.B.viaAxiom", "Study.A.extraPremise"]),
            (denied, ["Study.C.usesAxiom", "Study.B.viaAxiom", "Study.A.extraPremise"]),
            ("proof.rejected_dependency", ["Study.C.usesAxiom", "Study.B.viaAxiom"]),
        ]
        paths = [r for r in issues if r["code"] != "proof.hole"]
        self.assertCountEqual([(r["code"], r["evidence"]["dependencyPath"]) for r in paths], expected)
        for row in paths:
            route = row["evidence"]["dependencyPath"]
            self.assertEqual(row["file"], route[0].split(".")[1] + ".lath")
            self.assertEqual(row["declaration"], route[0].rsplit(".", 1)[1])
            self.assertEqual(row["revision"], blocked["revisions"][row["file"]])
            if len(route) > 1:
                self.assertEqual(row["evidence"]["dependency"], route[-1])
                self.assertIn(" → ".join(route), row["message"])
            self.assertEqual([(r["file"], r["span"]) for r in row["related"]],
                             [names[claim] for claim in route[1:]])
            self.assertTrue(all(r["message"] for r in row["related"]))
        claims = blocked["result"]["check"]["claims"]
        self.assertEqual({key: value["state"] for key, value in claims.items()}, {
            "Study.A.early": "incomplete", "Study.A.extraPremise": "axiom",
            "Study.B.middle": "incomplete", "Study.B.viaAxiom": "rejected",
            "Study.C.finalClaim": "incomplete", "Study.C.usesAxiom": "rejected",
        })
        self.assertTrue(all(claim["verified"] is False for claim in claims.values()))

        # A checked imported fact of the wrong type is a mathematical error.
        # Its related range belongs to the cited file, outside this projection.
        c.unlink()
        fact = lemma("selfEqual", "take n\n  by reflexivity").encode()
        wrong = ("import A\n" + lemma("wrong", "by A.selfEqual").replace("n = n", "n < n")).encode()
        a.write_bytes(fact)
        b.write_bytes(wrong)
        mismatch = self.lint(b, "--root", self.root, status=1)
        issue, = mismatch["diagnostics"]
        self.assertEqual(signature(issue), ("B.lath", span(wrong, "A.selfEqual"),
                                            "proof.reason_type_mismatch", "error", "none"))
        location, = issue["related"]
        self.assertEqual((location["file"], location["span"], location["message"]),
                         ("A.lath", span(fact, "selfEqual", "lemma "), "Type of the cited premise"))
        for field, relation in (("expected", "<"), ("actual", "=")):
            term = issue["evidence"][field]
            n = ["reference", "ℕ", term[2]]
            self.assertEqual(term, ["∀", "Prop", term[2], "ℕ", [relation, "Prop", n, n]])

        # Suggestions must be usable in the original scope. A projected name
        # is meaningful only inside the preserved checker evidence.
        a.write_text("lemma bound\n  show (0 : ℕ) < 0 + 1\nproof\n  by adding one\nend\n")
        step = "(0 : ℕ) ≤ 0 + 1  by A.bound"
        calculation = ("import A\nlemma larger\n  show (0 : ℕ) ≤ 0 + 1\nproof\n"
                       f"  calculation\n    {step}\nend\n").encode()
        b.write_bytes(calculation)
        mismatch = self.lint(b, "--root", self.root, status=1)
        issue, = mismatch["diagnostics"]
        self.assertEqual(signature(issue), ("B.lath", span(calculation, "A.bound"),
                                            "proof.reason_type_mismatch", "error", "review"))
        self.assertEqual(issue["actual"], {"reference": "A.bound", "type": "0 < 0 + 1"})
        self.assertIn("A.bound", issue["message"])
        self.assertNotIn("LathPaper", issue["message"])
        self.assertEqual(issue["suggestions"], [
            {"class": "review", "span": span(calculation, step), "text": "0 < 0 + 1  by A.bound",
             "revision": digest(calculation), "verified": False}])

        child = package / "Nested"
        child.mkdir()
        (child / "lath.toml").write_text(MANIFEST)
        other.write_text(MANIFEST.replace("Study", "Auxiliary")
                         + '[dependencies]\nStudy = {path="Nested", version="1.0.0"}\n')
        repeated = self.lint(self.root, status=2)
        self.assertEqual([signature(row) for row in repeated["diagnostics"]],
                         [(None, None, "package.cycle", "error", "none")])
        self.assertIn("Study", repeated["error"]["message"])
        print("U02 link trigger and clean controls", *sorted(LINK_ERRORS))

    def test_qualified_names(self):
        # Lean already has a declaration named hidden. The two local labels
        # below belong to separate modules and must each check in isolation.
        self.manifest.write_text(MANIFEST)
        a, b = self.root / "A.lath", self.root / "B.lath"
        facts = ("private define hidden : ℕ = 0\n"
                 "lemma bound\n  show (0 : ℕ) < 0 + 1\nproof\n  by adding one\nend\n").encode()
        step = "(0 : ℕ) ≤ 0 + 1  by A.bound"
        draft = ("import A\n-- π mentions hidden and A.bound\n"
                 "private lemma hidden\n  show (0 : ℕ) ≤ 0 + 1\nproof\n"
                 f"  calculation\n    {step}\nend\n").replace("\n", "\r\n").encode()
        correct = draft.replace("≤".encode(), b"<")
        a.write_bytes(facts)
        b.write_bytes(correct)
        self.relock()
        checked = self.lint(self.root)
        self.assertEqual(checked["diagnostics"], [])
        claims = checked["result"]["check"]["claims"]
        self.assertEqual(set(claims), {"Study.A.hidden", "Study.A.bound", "Study.B.hidden"})
        self.assertEqual(claims["Study.B.hidden"]["dependencies"], ["Study.A.bound"])
        for key, claim in claims.items():
            self.assertEqual((claim["id"], claim["name"]), (key, key.rsplit(".", 1)[1]))
            self.assertEqual(claim["state"], "verified")
            self.assertIs(claim["verified"], True)
            origins = claim["projection"]["origins"]
            self.assertEqual(origins[-1]["id"], key)
            names = [entry["name"] for entry in origins]
            self.assertRegex(names[-1], r"^LathPaper[0-9]+X")
            self.assertEqual(len(names), len(set(names)))
            proof = claim["proof"]
            self.assertIs(proof["audit"]["audited"], True)
            self.assertIs(proof["audit"]["comparison"]["corresponds"], True)
            for stage in ("first", "second"):
                result = proof[stage]["result"]
                self.assertEqual(result["status"], "accepted")
                self.assertEqual([d["name"] for d in result["declarations"]], names)

        # Change only the relation. Keep both the related premise and the
        # replacement anchored in the author's bytes, including CRLF.
        b.write_bytes(draft)
        failed = self.lint(b, "--root", self.root, status=1)
        self.assertNotEqual(failed["snapshot"], checked["snapshot"])
        claims = failed["result"]["check"]["claims"]
        self.assertEqual({key: row["state"] for key, row in claims.items()}, {
            "Study.A.hidden": "verified", "Study.A.bound": "verified", "Study.B.hidden": "rejected",
        })
        self.assertIs(claims["Study.B.hidden"]["verified"], False)
        issue, = failed["diagnostics"]
        self.assertEqual(signature(issue), ("B.lath", span(draft, "A.bound", "by "),
                                            "proof.reason_type_mismatch", "error", "review"))
        self.assertEqual((issue["declaration"], issue["revision"]), ("hidden", digest(draft)))
        self.assertEqual(issue["related"], [
            {"file": "A.lath", "span": span(facts, "bound", "lemma "), "message": "Type of the cited premise"}])
        self.assertEqual(issue["actual"], {"reference": "A.bound", "type": "0 < 0 + 1"})
        self.assertEqual(issue["expected"], "0 ≤ 0 + 1")
        self.assertIn("A.bound", issue["message"])
        self.assertEqual(issue["suggestions"], [
            {"class": "review", "span": span(draft, step), "text": "0 < 0 + 1  by A.bound",
             "revision": digest(draft), "verified": False}])
        original, = failed["result"]["diagnostics"]
        self.assertEqual(original["source"], {"line": 7, "text": step,
                                              "reasonColumn": ("    " + step).index("A.bound") + 1})
        for key in ("declaration", "declarationId", "origin", "message"):
            self.assertTrue(original[key])
            self.assertNotIn("LathPaper", original[key])

    def test_evidence(self):
        # Both names and a potential contradiction are visible in the draft.
        # None warrants a proof-use finding until this exact manuscript is checked.
        prohibited = {
            "lint.unused_variable", "lint.unused_assumption", "lint.vacuity",
            "lint.procedural", "lint.library_names",
        }
        # Interleave good and bad revisions on one resident worker. A result
        # for a previous proof or another budget cannot authorize a warning.
        changes = (b"?missing", b"sorry", b"admit", b"Lean Nat.zero_le m")
        variants = [WARNINGS.replace(b"by first", b"by " + item) for item in changes]
        short = "lemma raw\n  let n : ℕ\n  show n = n\nproof\n  by rfl\nend\n".encode()
        documents = [WARNINGS, *variants, WARNINGS, short]
        packets = []
        for i, source in enumerate(documents):
            params = {"source": source.decode(), "unit": self.main.name, "revision": digest(source)}
            if i == len(documents) - 2:
                params["budget"] = 0
            packets.append({"version": 2, "method": "lint", "id": i + 1, "params": params})
        frames = b"".join((json.dumps(p) + "\n").encode() for p in packets)
        replies = [json.loads(line, object_pairs_hook=unique)
                   for line in self.command(["serve"], data=frames).splitlines()]
        self.assertEqual(len(replies), len(documents))
        self.assertEqual(len({r["snapshot"] for r in replies}), len(documents))
        for packet, response in zip(packets, replies):
            self.assertEqual((response["command"], response["id"]), ("lint", packet["id"]))
            self.assertEqual(response["revisions"], {self.main.name: packet["params"]["revision"]})
            self.assertIsNone(response["error"])
            self.assertIs(response["result"]["verified"], False)
        successful, *failed, recovered = replies
        self.assertEqual(successful["exitCode"], 0)
        self.assertCountEqual([row["code"] for row in successful["diagnostics"]], list(ADVICE))
        for reply in failed:
            self.assertEqual(reply["exitCode"], 1)
            codes = {row["code"] for row in reply["diagnostics"]}
            self.assertTrue(codes.isdisjoint(prohibited), codes)
            self.assertIs(reply["result"]["check"]["verified"], False)
            self.assertTrue(any(row["severity"] == "error" and row["code"] not in ADVICE
                                for row in reply["diagnostics"]))
        for draft in failed[:3]:
            self.assertIn("proof.hole", [row["code"] for row in draft["diagnostics"]])
        # Lean can warn about declarations in a generated file after another
        # declaration fails. These do not describe uses in the author's proof.
        wrong = failed[-2]["diagnostics"]
        backend = [row for row in wrong if row["code"] not in ADVICE]
        self.assertTrue(all(row["severity"] == "error" for row in backend), backend)
        self.assertFalse(any("unused variable" in row["message"] for row in wrong))
        expected_span = span(variants[-1], "by Lean Nat.zero_le m\n")
        self.assertTrue(any(row["span"] == expected_span and "type mismatch" in row["message"]
                            and "0 ≤ m" in row["message"] and "m = m" in row["message"]
                            for row in backend), backend)
        exhausted = failed[-1]
        self.assertIn("derive.exhausted", [row["code"] for row in exhausted["diagnostics"]])
        self.assertEqual(recovered["exitCode"], 0)
        self.assertEqual(recovered["result"]["check"]["completion"]["evidence"], "checked")
        self.assertEqual(len(recovered["diagnostics"]), 1, recovered["diagnostics"])
        finding, = recovered["diagnostics"]
        self.assertEqual(signature(finding), ("Main.lath", span(short, "rfl"),
                                               "lint.shorthand", "warning", "review"))
        self.assertEqual([s["text"] for s in finding["suggestions"]], ["Lean rfl"])
        self.assertIs(finding["evidence"]["identicalEmission"], True)
        self.assertEqual(finding["evidence"]["previewRevision"], digest(short.replace(b"rfl", b"Lean rfl")))
        self.main.write_bytes(WARNINGS)
        unavailable = self.lint(self.main, status=3, env=dict(os.environ, LEAN_PATH=str(self.root)))
        self.assertEqual(unavailable["error"]["code"], "package.environment")
        self.assertIsNone(unavailable["result"])
        self.assertEqual(successful["snapshot"], unavailable["snapshot"])
        self.assertNotEqual(exhausted["snapshot"], unavailable["snapshot"])

    def test_policy(self):
        self.main.write_bytes(ERRORS)
        forbidden = set(MANDATORY) | LINK_ERRORS | {
            "scope.unbound", "type.mismatch", "proof.rejected_dependency", "proof.conjecture",
            "derive.exhausted", "proof.search_limit", "backend.unavailable", "evidence.missing",
            "package.lock_mismatch", "verification.failed", "correspondence.mismatch",
            "claim.changed", "axiom.*", "proof.*", "lint.unknown", "*",
        }
        # Even a nominally unchanged error level is outside the advisory allowlist.
        for key in sorted(forbidden):
            for value in ("off", "warning", "error"):
                with self.subTest(id=key, option=value):
                    self.manifest.write_text(levels({key: value}))
                    refused = self.lint(self.main, status=2, human=False)
                    self.assertEqual(refused["error"]["code"], "input.error")
                    self.assertIn(f"no advisory override for {key}", refused["error"]["message"])
                    self.assertIsNone(refused["result"])
        self.manifest.unlink()
        for flag in (["--allow", "proof.hole"], ["--suppress", "scope.duplicate"],
                     ["--ignore", "module.cycle"], ["--skip-verification"],
                     ["--write"], ["--fix"], ["--budget", "4097"]):
            with self.subTest(flag=flag):
                refused = self.lint(self.main, *flag, status=2)
                self.assertEqual(refused["error"]["code"], "invalid_params")
        params = [
            {"source": ERRORS.decode(), "unit": self.main.name, field: data}
            for field, data in (
                ("levels", {"proof.hole": "off"}), ("settings", {"scope.capture": "warning"}),
                ("lint", {"levels": {"module.cycle": "off"}}), ("verified", True),
                ("approval", ["unpaid"]), ("evidence", {"audited": True}),
            )
        ]
        for command in ("serve", "editor", "agent"):
            packets = [{"version": 2, "id": i, "method": "lint", "params": p}
                       for i, p in enumerate(params, 1)]
            lines = self.command([command], data=b"".join((json.dumps(p) + "\n").encode() for p in packets))
            replies = [json.loads(line, object_pairs_hook=unique) for line in lines.splitlines()]
            self.assertEqual(len(replies), len(packets))
            for request, response in zip(packets, replies):
                self.assertEqual((response["id"], response["exitCode"], response["error"]["code"]),
                                 (request["id"], 2, "invalid_params"))
                self.assertIsNone(response["result"])

    def test_rust_controls(self):
        expected = [
            "lint::project::tests::projected_names_in_diagnostics",
            "lint::project::tests::rejects_stale_origins",
            "lint::proof::tests::consecutive_applications_respect_proof_blocks",
            "lint::mandatory::tests::implication_reports_the_result_of_the_application",
            "lint::mandatory::tests::specialization_reports_the_instantiated_type",
            "lint::mandatory::tests::direct_mismatch_retains_the_cited_premise",
            "lint::mandatory::tests::descriptions_include_the_goal_context_and_dependency_path",
        ]
        result = subprocess.run(
            ["cargo", "test", "--offline", "--locked", "--lib", "--release", "--",
             "--exact", *expected, "--test-threads=1"],
            cwd=ROOT, capture_output=True, text=True, timeout=900)
        self.assertEqual(result.returncode, 0, result.stderr[-1000:] + result.stdout[-2000:])
        names = re.findall(r"^test (\S+) \.\.\. ok$", result.stdout, re.MULTILINE)
        self.assertCountEqual(names, expected)
        self.assertIn(f"{len(expected)} passed; 0 failed; 0 ignored;", result.stdout)
        print("U02 Rust controls", *names)

    def test_snapshot(self):
        self.main.write_bytes(ERRORS)
        rejected = self.lint(self.main, status=1, human=False)
        analysis = json.loads(self.command(["ir", self.main, "--json"]), object_pairs_hook=unique)
        self.assertEqual(analysis["snapshot"], rejected["snapshot"])
        self.assertEqual(analysis["revisions"], rejected["revisions"])
        self.assertEqual([(row["code"], row["span"]) for row in analysis["diagnostics"]],
                         [(row["code"], row["span"]) for row in rejected["diagnostics"]])
        params = {"source": ERRORS.decode(), "unit": self.main.name, "revision": digest(ERRORS),
                  "snapshot": rejected["snapshot"]}
        calls = [{"version": 2, "method": "lint", "id": 1, "params": params},
                 {"version": 2, "method": "lint", "id": 2, "params": dict(params, source=CLEAN.decode())}]
        frames = b"".join((json.dumps(c) + "\n").encode() for c in calls)
        for transport in ("serve", "editor", "agent"):
            result, conflict = [json.loads(line, object_pairs_hook=unique)
                                for line in self.command([transport], data=frames).splitlines()]
            self.assertEqual(result["id"], 1)
            for field in ("snapshot", "revisions", "diagnostics", "command", "exitCode"):
                self.assertEqual(result[field], rejected[field], (transport, field))
            self.assertEqual((conflict["id"], conflict["exitCode"], conflict["error"]["code"]),
                             (2, 2, "edit.conflict"))
            self.assertIsNone(conflict["result"])
        self.main.write_bytes(CLEAN)
        self.manifest.write_text(MANIFEST)
        absent = self.lint(self.main, status=2)
        self.assertEqual(absent["error"]["code"], "package.lock_mismatch")
        self.relock()
        original = self.lock.read_bytes()
        self.lock.write_bytes(original + b"\n")
        mismatch = self.lint(self.main, "--root", self.root, status=2)
        self.assertEqual(mismatch["error"]["code"], "package.lock_mismatch")
        self.lock.write_bytes(original)
        self.manifest.write_text(MANIFEST + "# a stale dependency snapshot\n")
        stale = self.lint(self.root, status=2)
        self.assertEqual(stale["error"]["code"], "package.lock_mismatch")
        self.manifest.write_text(MANIFEST)
        self.main.unlink()
        empty = self.lint(self.root, status=2)
        self.assertEqual(empty["error"]["code"], "package.empty")
        conflict = self.lint(self.root, "--snapshot", "0" * 64, status=2)
        self.assertEqual(conflict["error"]["code"], "edit.conflict")
        self.assertIsNone(conflict["snapshot"])
        self.assertIsNone(conflict["revisions"])
        self.assertEqual(conflict["identityReason"], conflict["error"]["message"])
