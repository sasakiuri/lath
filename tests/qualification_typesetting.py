"""D02. Compare a locked two-unit manuscript to written formulas and an actual PDF."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tests.qualification_modules import MANIFEST, snapshot, unique
from tools.spec_mir import export


ROOT = Path(__file__).resolve().parents[1]
PROBE = ROOT / "target/release/examples/paper_probe"
PAPER = ROOT / "crates/lath/examples/paper"
BASE, RESULT, CLAIMS = [(PAPER / f"{file}.lath").read_bytes().decode()
                        for file in ("Base", "Result", "Claims")]
CITATION = "A. Author, Order theory."
EXPECTED = {
    "n + 1": "(n + 1)",
    "∀ n : ℕ, n = n": r"(\forall n \in \mathbb{N},\; (n = n))",
    "∀ m : ℕ, m = m": r"(\forall m \in \mathbb{N},\; (m = m))",
    "∀ k : ℕ, k = k": r"(\forall k \in \mathbb{N},\; (k = k))",
    "∀ n : ℕ, Base.next n = n + 1": r"(\forall n \in \mathbb{N},\; (\mathrm{Base.next}(n) = (n + 1)))",
    "n < Base.next n": r"(n < \mathrm{Base.next}(n))",
    "n ≤ m": r"(n \le m)",
    "⊥": r"\bot",
}
INERT = r"An inert \UnrecognizedPaperCommand{A} & 50% # _ ~ $ ^ ^^41"


def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode()


def digest(value):
    return sha256(value).hexdigest()


def excerpt(text, span):
    a, b = span
    assert type(a) is type(b) is int and 0 <= a < b <= len(text.encode())
    return text.encode()[a:b].decode()


class TypesettingTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(TemporaryDirectory()))
        self.root = self.base / "Study"
        self.root.mkdir()

    def run_probe(self, mode, approvals=(), error=None):
        before = snapshot(self.base)
        p = subprocess.run([PROBE, mode], cwd=ROOT, timeout=900, capture_output=True,
                           input=encode({"root": str(self.root), "approvals": approvals}))
        self.assertEqual(p.returncode, 0, p.stderr[:1000])
        self.assertEqual(p.stderr, b"")
        if mode != "lock":
            self.assertEqual(snapshot(self.base), before)
        reply = json.loads(p.stdout, object_pairs_hook=unique)
        if error:
            self.assertEqual(set(reply), {"error"})
            self.assertEqual(reply["error"]["message"].split(":")[0], error)
            print("D02 rejected", error)
        else:
            self.assertNotIn("error", reply, reply.get("error"))
        return reply

    def project(self, result=RESULT, base=BASE, entries=None):
        self.sources = {"Study.Base": base, "Study.Result": result}
        for unit, source in self.sources.items():
            (self.root / (unit.split(".")[1] + ".lath")).write_bytes(source.encode())
        manifest = MANIFEST
        if "bibliography" in result or entries is not None:
            self.entries = [["Order", CITATION]] if entries is None else entries
            data = encode([1, "sources", self.entries])
            self.book = self.root / f"sources.{digest(data)}.bib"
            self.book.write_bytes(data)
            manifest += f'\n[paper]\nbibliography = "{self.book.name}"\n'
        (self.root / "lath.toml").write_text(manifest)
        self.build = self.run_probe("lock")
        self.assertIs(self.build["verified"], False)
        self.assertEqual(self.build["order"], ["Study.Base", "Study.Result"])
        self.assertEqual(self.build["lockSha256"], digest((self.root / "lath.lock").read_bytes()))

    def formulas(self, report, count):
        self.assertEqual(report["version"], 1)
        self.assertEqual(report["format"], "lath.paper")
        for key in ("snapshot", "lockSha256"):
            self.assertEqual(report[key], self.build[key])
        # Independently locate the expressions before inspecting any TeX.
        # A local oracle cannot resolve Base.next in the consumer. Its type
        # and exact expected application are given by the written examples.
        expected = {}
        for unit, source in self.sources.items():
            graph = export(source, unit=unit)
            nodes = {r["id"]: r for r in graph["nodes"]}
            spans = {r["id"]: r["span"] for r in graph["syntax"]}
            for edge in graph["edges"]:
                if edge["role"] not in {"body", "formula", "conclusion", "proposition"}:
                    continue
                if nodes[edge["from"]]["kind"] not in {"paper", "declaration", "binder"}:
                    continue
                node = nodes[edge["to"]]
                span = spans[node["origin"]]
                original = excerpt(source, span)
                expected[unit, edge["to"]] = (
                    edge["from"], edge["role"], span, EXPECTED[original],
                    node.get("type") or "Prop", digest(source.encode()),
                )
        self.assertEqual(len(expected), count)
        self.assertEqual(len(report["formulas"]), count)
        end = 0
        for row in report["formulas"]:
            self.assertEqual(tuple(row[k] for k in ("owner", "role", "source", "tex", "type", "revision")),
                             expected.pop((row["unit"], row["id"])))
            self.assertEqual(excerpt(report["tex"], row["generated"]), row["tex"])
            self.assertGreaterEqual(row["generated"][0], end)
            end = row["generated"][1]
        self.assertEqual(expected, {})

    def pdf(self, report):
        output = Path(self.enterContext(TemporaryDirectory()))
        tex = report["tex"]
        self.assertNotIn("\\UnrecognizedPaperCommand", tex)
        self.assertNotIn("^^41", tex)
        (output / "paper.tex").write_bytes(tex.encode())
        env = dict(PATH=os.environ["PATH"], HOME=str(output), openin_any="p", openout_any="p",
                   SOURCE_DATE_EPOCH="1704067200", TZ="UTC")
        for _ in range(2):
            result = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                     "-interaction=nonstopmode", "paper.tex"], env=env,
                                    cwd=output, capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stdout[-1600:])
        log = (output / "paper.log").read_text(errors="replace")
        self.assertNotRegex(log, r"(?i)undefined|multiply defined|missing character|rerun to get|overfull")
        pdf = (output / "paper.pdf").read_bytes()
        self.assertTrue(pdf.startswith(b"%PDF-"))
        text = subprocess.check_output(["pdftotext", "paper.pdf", "-"], cwd=output, env=env,
                                       timeout=30).decode()
        self.assertNotIn("??", text)
        self.assertIn("An order on the natural numbers", " ".join(text.split()))
        print("D02 PDF", report["state"], digest(tex.encode()), digest(pdf))
        return " ".join(text.split())

    def book_links(self, r):
        self.assertEqual(r["bibliography"]["entries"], self.entries)
        self.assertEqual(r["bibliography"]["sha256"], digest(encode([1, "sources", self.entries])))
        self.assertEqual(r["bibliography"]["resourceSha256"], digest(self.book.read_bytes()))
        citation, = r["citations"]
        self.assertEqual((citation["unit"], citation["entry"], citation["key"]),
                         ("Study.Result", 0, "Order"))
        self.assertEqual([x["target"] for x in r["references"]],
                         ["Study.Base.identity", "Study.Base.next", "Study.Result.higher"])
        for link in r["references"]:
            self.assertEqual(r["tex"].count("\\label{" + link["label"] + "}"), 1)
            self.assertIn(link["label"], excerpt(r["tex"], link["generated"]))

    def proof(self, row, state):
        self.assertEqual(row["state"], state)
        self.assertIs(row["verified"], state == "verified")
        proof = row["proof"]
        self.assertIs(proof["verified"], True)
        self.assertEqual(proof["state"], "verified")
        self.assertEqual(proof["completion"]["evidence"], "checked")
        self.assertEqual(proof["first"]["result"]["declarations"],
                         proof["second"]["result"]["declarations"])
        self.assertIs(proof["audit"]["comparison"]["corresponds"], True)
        self.assertIs(proof["audit"]["audited"], True)
        self.assertEqual(proof["revision"], digest(row["projection"]["source"].encode()))

    def test_checked_paper(self):
        self.project()
        r = self.run_probe("render")
        self.assertEqual(r["state"], "verified")
        self.assertIs(r["verified"], True)
        self.formulas(r, 4)
        self.book_links(r)
        self.assertEqual(set(r["claims"]), {"Study.Base.next", "Study.Result.higher"})
        for row in r["claims"].values():
            self.proof(row, "verified")
        text = self.pdf(r)
        self.assertIn("Verified", text)
        self.assertIn(CITATION, text)

    def test_qualified_names(self):
        # The pinned import already declares "hidden". Reserve the first
        # generated prefix in author text too, independently of the linker.
        definition = "define hidden : ℕ = 0\n"
        theorem = "lemma exposed\n  show Base.hidden = (0 : ℕ)\nproof\n  by Lean rfl\nend\n"
        base = "module Base\n-- Preserve LathPaper0XDecl0 and hidden.\n" + definition
        result = "module Result\nimport Base\nreference Base.hidden\n" + theorem
        self.project(result, base)
        report = self.run_probe("render")
        self.assertEqual(report["state"], "verified")
        self.assertIs(report["verified"], True)
        self.assertEqual(report["diagnostics"], [])
        self.assertEqual(report["snapshot"], self.build["snapshot"])
        ids = ["Study.Base.hidden", "Study.Result.exposed"]
        aliases = ["LathPaper1XDecl0", "LathPaper1XDecl1"]
        original = [definition, theorem]
        projected = [
            "define LathPaper1XDecl0 : ℕ = 0\n",
            "lemma LathPaper1XDecl1\n  show LathPaper1XDecl0 = (0 : ℕ)\nproof\n  by Lean rfl\nend\n",
        ]
        self.assertEqual(set(report["claims"]), set(ids))
        items = [item for item in report["items"] if "claim" in item]
        self.assertEqual([item["claim"] for item in items], ids)
        ref, = report["references"]
        self.assertEqual((ref["target"], ref["label"]), (ids[0], "L1"))
        self.assertNotIn("LathPaper", report["tex"])
        for i, key in enumerate(ids):
            unit, name = key.rsplit(".", 1)
            path = unit.split(".")[-1] + ".lath"
            source = self.sources[unit]
            self.assertEqual((self.root / path).read_bytes(), source.encode())
            claim = report["claims"][key]
            self.proof(claim, "verified")
            self.assertEqual((claim["id"], claim["name"], claim["unit"], claim["path"]),
                             (key, name, unit, path))
            self.assertEqual(claim["revision"], digest(source.encode()))
            self.assertEqual(excerpt(source, claim["source"]), original[i])
            self.assertEqual((claim["dependencies"], claim["closure"]), (ids[:i], ids[:i]))
            self.assertEqual(claim["axioms"], [])
            item = items[i]
            self.assertEqual((item["value"], item["label"]), (name, f"L{i+1}"))
            self.assertIn(key, excerpt(report["tex"], item["generated"]))
            projection = claim["projection"]
            self.assertEqual(projection["source"], "".join(part + "\n" for part in projected[:i+1]))
            self.assertEqual(len(projection["origins"]), i + 1)
            for j, origin in enumerate(projection["origins"]):
                owner = report["claims"][ids[j]]
                for field in ("id", "path", "revision", "source"):
                    self.assertEqual(origin[field], owner[field])
                self.assertEqual(origin["name"], aliases[j])
                self.assertEqual(origin["assumptions"], [])
                self.assertEqual(excerpt(projection["source"], origin["projected"]), projected[j])
            proof = claim["proof"]
            self.assertEqual(proof["unit"], key)
            self.assertEqual(proof["emission"]["names"], aliases[:i+1])
            for stage in ("first", "second"):
                rows = proof[stage]["result"]["declarations"]
                self.assertEqual([d["name"] for d in rows], aliases[:i+1])
                self.assertEqual([d["kind"] for d in rows], ["def", "theorem"][:i+1])
                for j, row in enumerate(rows):
                    self.assertEqual(set(row["dependencies"]) & set(aliases), set(aliases[:j]))
                    self.assertEqual(row["axioms"], [])
                    types = {n["name"] for n in row["typeExpr"]["nodes"] if n["kind"] == "const"}
                    self.assertIn("Nat", types)
                    self.assertEqual(types & set(aliases), set(aliases[:j]))

        # A fresh alias may not repair an invalid comparison with a real number.
        (self.root / "Result.lath").write_text(result.replace("(0 : ℕ)", "(0 : ℝ)"))
        self.run_probe("offline", error="type.mismatch")

    def test_unavailable(self):
        self.project()
        for mode in ("offline", "cancel", "unbound"):
            r = self.run_probe(mode)
            diagnostic = "paper.session_revoked" if mode != "offline" else "paper.backend_unavailable"
            self.assertEqual(r["diagnostics"], [{"code": diagnostic}])
            self.assertEqual(r["state"], "unavailable")
            self.assertIs(r["verified"], False)
            self.assertTrue(r["claims"])
            self.assertEqual({row["state"] for row in r["claims"].values()}, {"unavailable"})
            self.formulas(r, 4)
            self.book_links(r)
            text = self.pdf(r)
            self.assertIn("Verification unavailable", text)
            self.assertNotIn("Verified", text)

    def test_conditions(self):
        self.project(CLAIMS)
        revision = digest(CLAIMS.encode())
        approval = [[revision, "original"]]
        r = self.run_probe("render", approval)
        self.assertIs(r["verified"], False)
        self.formulas(r, 10)
        claims = r["claims"]
        prefix = "Study.Result."
        self.assertEqual(set(claims), {"Study.Base.next"} | {prefix + n for n in
                         ("original", "dependent", "indirect", "localBound", "higher", "trial", "openClaim")})
        for name in ("Study.Base.next", prefix + "localBound", prefix + "higher"):
            self.proof(claims[name], "verified")
        axiom = prefix + "original"
        self.assertEqual(claims[axiom]["state"], "axiom")
        self.assertIs(claims[axiom]["authorized"], True)
        for name in ("dependent", "indirect"):
            row = claims[prefix + name]
            self.proof(row, "conditional")
            self.assertEqual(row["axioms"], [axiom])
        for name, state in (("trial", "conjecture"), ("openClaim", "incomplete")):
            self.assertEqual(claims[prefix + name]["state"], state)
            self.assertIs(claims[prefix + name]["verified"], False)
        text = self.pdf(r)
        for marker in ("Axiom", "Conditional", "Verified", "Conjecture", "Incomplete", "missing"):
            self.assertIn(marker, text)
        self.assertRegex(text, r"Hypothesis|Assumption")
        for stale in ([], [["0" * 64, "original"]], [[revision, "unrelated"]]):
            refused = self.run_probe("offline", stale)
            self.assertIs(refused["claims"][axiom]["authorized"], False)
            self.assertNotIn(refused["claims"][prefix + "dependent"]["state"], ("conditional", "verified"))

    def test_escape(self):
        prose = "prose " + encode(INERT).decode() + "\r\n"
        result = RESULT.replace('section "The bound"\n', 'section "The bound"\n' + prose)
        self.project(result, base=BASE.replace("\n", "\r\n"), entries=[["Order", INERT]])
        r = self.run_probe("offline")
        self.formulas(r, 4)
        self.book_links(r)
        text = self.pdf(r)
        self.assertEqual(text.count("UnrecognizedPaperCommand"), 2)

    def test_invalid_links(self):
        self.project()
        target = self.root / "Result.lath"
        for before, after in (("reference higher", "reference Missing"),
                              ("reference Base.next", "reference Base.other")):
            target.write_bytes(RESULT.replace(before, after).encode())
            self.run_probe("offline", error="module.unbound")
        for before, after, issue in (
            ("reference higher", "reference higher\nreference higher", "duplicate"),
            ("reference Base.next", "reference Base.next\nreference next", "duplicate"),
            ("cite Order", "cite Missing", "unresolved"),
            ("cite Order", "cite Order\ncite Order", "duplicate"),
            ("bibliography sources", "bibliography other", "unresolved"),
            ("bibliography sources", "", "unresolved"),
            ("section", "title", "metadata"),
        ):
            target.write_bytes(RESULT.replace(before, after).encode())
            self.run_probe("offline", error="document." + issue)
        target.write_bytes(RESULT.encode())
        self.book.write_bytes(self.book.read_bytes() + b" ")
        self.run_probe("offline", error="document.stale")
        self.book.unlink()
        self.run_probe("offline", error="document.unresolved")
        for entries, issue in (([["Order", "A"], ["Order", "B"]], "duplicate"),
                               ([["Bad.Key", "A"]], "bibliography"), ([], "bibliography")):
            self.project(entries=entries)
            self.run_probe("offline", error="document." + issue)

    def test_rust_controls(self):
        expected = {
            "paper::tests::escapes_text_and_pins_the_index",
            "paper::tests::retains_typed_operations_and_origins",
            "paper::claims::tests::dependencies_and_holes",
            "paper::claims::tests::exact_approvals",
            "paper::claims::tests::identifiers_survive_projection_without_global_capture",
            "paper::claims::tests::checked_and_conditional",
        }
        p = subprocess.run(["cargo", "test", "--locked", "--offline", "--lib",
                            "--features", "qualification", "--", "paper::",
                            "--test-threads=1", "--show-output"],
                           cwd=ROOT, capture_output=True, text=True, timeout=900)
        self.assertEqual(p.returncode, 0, p.stderr[-1000:] + p.stdout[-1000:])
        names = re.findall(r"^test (\S+) \.\.\. ok$", p.stdout, re.MULTILINE)
        self.assertCountEqual(names, expected)
        self.assertIn("6 passed; 0 failed; 0 ignored;", p.stdout)
        print("D02 controls", *names)
