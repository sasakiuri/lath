"""Q01. Trace requirements to suites and exercise the published client examples."""

from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import tomllib
import unittest

from tests import qualification_ci as ci, qualification_service as service
from tests.qualification_modules import snapshot, unique
from tools import install, qualify

ROOT = qualify.ROOT
RELEASE = ROOT / "docs/release"
LEDGER = ROOT / "docs/milestones/tasks.toml"
REQUIREMENTS = "4320fede31d1ab127aca3e6a63f5919a64f9d3bf14b53020fc3822c140118e21"
BASELINE = {"B01": "make check-all", "B02": "pilot, completion, vocabulary",
            "B03": "architecture, worker, syntax", "S01": "tests.test_specification"}
LATER = {"Q02", "Q03", "Q04", "C01", "C02", "C03", "C04", "C05", "V01"}
GATES = {f"G{n:02d}" for n in range(1, 16)}


def table(name):
    rows = []
    for line in (RELEASE / name).read_text().splitlines():
        if re.match(r"^\| [A-Z][0-9]{2} ", line):
            rows.append([s.strip() for s in line.strip("|").split("|")])
    return rows


def requirements(ledger):
    fields = ("id", "title", "priority", "dependencies", "acceptance", "verify")
    frozen = [{k: task[k] for k in fields} for task in ledger if task["priority"] in ("P0", "P1")]
    data = json.dumps(sorted(frozen, key=lambda row: row["id"]), sort_keys=True, ensure_ascii=False)
    return sha256(data.encode()).hexdigest()


class ContractTests(unittest.TestCase):
    def setUp(self):
        self.ledger = tomllib.loads(LEDGER.read_text())["task"]

    def trace(self, rows):
        mandatory = {t["id"]: t for t in self.ledger if t["priority"] == "P0"}
        self.assertEqual(len(mandatory), 44)
        self.assertCountEqual([r[0] for r in rows], list(mandatory))
        self.assertEqual(requirements(self.ledger), REQUIREMENTS)
        observed = set()
        for key, suite, check, gates in rows:
            task = mandatory[key]
            self.assertTrue(check)
            self.assertTrue(gates.split())
            self.assertLessEqual(set(gates.split()), GATES)
            observed.update(gates.split())
            if key in BASELINE:
                self.assertEqual(suite, BASELINE[key])
            elif key in LATER:
                self.assertEqual(suite, key)
                self.assertTrue(task["verify"].endswith("python3 tools/qualify.py run " + key))
                if task["status"] in ("Implemented", "Verified", "Done"):
                    self.assertIn(key, qualify.SUITES)
            else:
                spec = qualify.SUITES[key]
                self.assertEqual(suite, spec.module)
                self.assertTrue(spec.cases)
                if key != "E01":
                    self.assertEqual(task["verify"], "python3 tools/qualify.py run " + key)
        self.assertEqual(observed, GATES)
        matrix = {row[0]: set(row[3].split()) for row in rows}
        for task in ("U01", "P02"):
            self.assertLessEqual({"G07", "G11"}, matrix[task])
        self.assertLessEqual({"G05", "G07"}, matrix["U02"])
        self.assertIn("G03", matrix["U03"])
        self.assertLessEqual({"G03", "G07", "G11"}, matrix["U04"])

    def decisions(self, rows):
        optional = [t for t in self.ledger if t["priority"] == "P1"]
        self.assertEqual(len(optional), 6)
        self.assertCountEqual([r[0] for r in rows], [t["id"] for t in optional])
        self.assertEqual({t["status"] for t in optional}, {"Deferred"})
        for key, owner, reviewer, impact, mitigation, trigger in rows:
            self.assertTrue(owner.endswith(" maintainer"))
            self.assertEqual(reviewer, "Codex")
            for field in (impact, mitigation, trigger):
                self.assertGreater(len(field.split()), 5, key)

    def test_coverage(self):
        rows = table("coverage.md")
        self.trace(rows)
        for bad in (rows[:-1], rows + rows[:1], [rows[0], *rows[:-1]]):
            with self.assertRaises(AssertionError):
                self.trace(bad)
        for column, value in ((1, "tests.qualification_other"), (2, ""), (3, "G00")):
            altered = [row.copy() for row in rows]
            next(row for row in altered if row[0] == "U04")[column] = value
            with self.assertRaises(AssertionError):
                self.trace(altered)
        for key in ("acceptance", "verify", "dependencies"):
            altered = [row.copy() for row in self.ledger]
            altered[0][key] = ""
            self.assertNotEqual(requirements(altered), REQUIREMENTS)
        print("Q01 traced", len(rows), "mandatory obligations across", len(GATES), "gates",
              REQUIREMENTS, flush=True)

    def test_dispositions(self):
        rows = table("scope.md")
        self.decisions(rows)
        for index in range(1, 6):
            altered = [row.copy() for row in rows]
            altered[-1][index] = ""
            with self.assertRaises(AssertionError):
                self.decisions(altered)
        with self.assertRaises(AssertionError):
            self.decisions(rows[:-1])
        print("Q01 scope", *(r[0] for r in rows), flush=True)

    def test_inventory(self):
        paths = set(path for path in qualify.SUITES["Q01"].inputs
                    if path.startswith("docs/specification/"))
        paths.update(("docs/protocol.md", "docs/naming.md", "docs/installation.md",
                      "docs/release/contracts.md", "docs/release/scope.md",
                      "docs/release/coverage.md", "examples/strict_bound.lath",
                      "examples/strict_bound.lean"))
        expected = [f"{qualify.file_hash(ROOT / path)}  {path}\n" for path in sorted(paths)]
        frozen = (RELEASE / "public-contracts.sha256").read_text()
        self.assertEqual(len(paths), 45)
        self.assertEqual("".join(expected), frozen)
        print("Q01 frozen files", len(paths), sha256(frozen.encode()).hexdigest(), flush=True)

    def test_references(self):
        bound = set(qualify.SUITES["Q01"].inputs) | set(qualify.POLICY) | {"tools/qualify.py"}
        for name in ("contracts.md", "scope.md", "coverage.md"):
            doc = (RELEASE / name).read_text()
            for link in re.findall(r"\]\(([^)]+)\)", doc):
                path, _, anchor = link.partition("#")
                target = (RELEASE / path).resolve(strict=True)
                self.assertIn(target.relative_to(ROOT).as_posix(), bound)
                if anchor:
                    headings = re.findall(r"^#+ (.+)$", target.read_text(), re.M)
                    self.assertIn(anchor, {h.lower().replace(" ", "-") for h in headings})
        reference = (RELEASE / "contracts.md").read_text()
        for name in ("grammar.toml", "language.md", "catalog.md", "toolchain.md",
                     "service.md", "service.schema.json", "audit.md", "mir.md", "ci.md",
                     "lsp.md", "installation.md", "scope.md", "coverage.md"):
            self.assertIn("/" + name if name not in ("scope.md", "coverage.md") else "(" + name,
                          reference)
        schema = json.loads((ROOT / "docs/specification/service.schema.json").read_bytes(),
                            object_pairs_hook=unique)
        self.assertEqual(schema["$schema"], "https://json-schema.org/draft/2020-12/schema")
        self.assertEqual(schema["oneOf"], [{"$ref": "#/$defs/" + section}
                                         for section in ("request", "response", "legacyResponse")])
        print("Q01 references and schema checked", flush=True)

    def test_walkthrough(self):
        doc = (RELEASE / "contracts.md").read_text()
        commands = (("doctor",), ("inspect", "strict_bound.lath", "strict_bound", "s1"),
                    ("check", "strict_bound.lath"),
                    ("verify", "strict_bound.lath", "--against", "strict_bound.lean",
                     "--expand", "strict_bound"), ("ci", "strict_bound.lath"))
        self.assertEqual(re.findall(r"```sh\n(.*?)```", doc, re.S),
                         ["".join("lath " + " ".join(argv) + " --json\n" for argv in commands)])
        (frame,) = re.findall(r"```json\n(.*?)```", doc, re.S)
        request = json.loads(frame, object_pairs_hook=unique)
        self.assertEqual(request, {"version": 2, "id": 1, "method": "verify", "params": {
            "unit": "Main.lath",
            "source": "lemma keep\nlet x : ℕ\nshow x = x\nproof\nby reflexivity\nend\n"}})
        root = Path(self.enterContext(TemporaryDirectory()))
        prefix, paper = root / "installed", root / "paper"
        paper.mkdir()
        install.install(prefix)
        for suffix in ("lean", "lath"):
            shutil.copyfile(ROOT / "examples" / f"strict_bound.{suffix}",
                            paper / f"strict_bound.{suffix}")
        before = snapshot(paper)

        def run(*args, data=None):
            process = subprocess.run([prefix / "bin/lath", *args], cwd=paper, input=data,
                                     capture_output=True, timeout=600, env={"PATH": ""})
            self.assertEqual((process.returncode, process.stderr), (0, b""), process.stdout[:320])
            reply = json.loads(process.stdout, object_pairs_hook=unique)
            self.assertEqual((reply["exitCode"], reply["error"]), (0, None))
            service.ServiceTests().envelope(reply)
            self.assertEqual(snapshot(paper), before)
            return reply

        identities = set()
        for argv in commands:
            reply = run(*argv, "--json")
            name = argv[0]
            self.assertEqual(reply["command"], name)
            result = reply["result"]
            self.assertIs(result["verified"], name == "verify")
            if name != "doctor":
                identities.add(reply["snapshot"])
            if name == "verify":
                self.assertIs(result["statementPreserved"], True)
                self.assertEqual(result["lean"]["unapproved"], {"strict_bound": []})
                self.assertTrue(result["lean"]["expansions"]["strict_bound"])
            elif name == "inspect":
                self.assertEqual(result["assumptions"], {"hab": "a ≤ b", "hbc": "b < c"})
            elif name == "ci":
                ci.CiTests().report(reply, 0)
            print("Q01 installed", name, reply["snapshot"], flush=True)
        self.assertEqual(len(identities), 1)
        self.assertNotIn(None, identities)
        streamed = run("serve", "--protocol", "2", data=frame.encode())
        self.assertEqual((streamed["id"], streamed["command"]), (1, "verify"))
        self.assertEqual(streamed["revisions"], {"Main.lath": service.digest(request["params"]["source"])})
        self.assertIs(streamed["result"]["verified"], True)
        self.assertEqual(streamed["result"]["lean"]["unapproved"], {"keep": []})
        print("Q01 stream", streamed["snapshot"], flush=True)
