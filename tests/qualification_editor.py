"""A04. Drive the released command and protocol boundaries over the public split."""

from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
from queue import Queue
import re
import subprocess
from tempfile import TemporaryDirectory
from threading import Thread
import unittest

from lath.backend import ALLOWED, ROOT, checked_result
from tests.qualification_explicit import check_inventory
from tests.qualification_modules import BINARY, MANIFEST, snapshot, unique
from tests import qualification_service as service
from tests.qualification_service import digest, frame
from tools.spec_mir import export


# Never infer success from an empty or shrinking glob. Include the independent
# proof fixtures, both paper configurations and all three linked packages.
BOUNDS = "larger split_bound step_bound strict_bound successor".split()
STANDALONE = {
    "examples": BOUNDS,
    "examples/semantic": "clearly larger maps methods reasoning".split(),
    "benchmarks": ["sandwich", "two_steps"],
    "benchmarks/fixtures/explicit": BOUNDS,
    "crates/lath/examples/derive": ["logic"],
    "crates/lath/examples/explicit": ["algebra", "logic", "sets", "witnesses"],
}
PAPER = "crates/lath/examples/paper"
PROJECT = "crates/lath/examples/project_conversion"
LINKED = {PAPER: ["Base", "Claims", "Result"], PROJECT: ["Seed", "Base", "Tools", "Conclusion"]}

CHAIN = (
    "-- π 🧮  <= calc\r\ntheorem  chain\r\nlet a,b,c:ℝ\r\nassume hab:a<=b\r\n"
    "assume hbc:b<c\r\nshow a<c\r\nproof\r\ncalc\r\na<=b by hab -- ≤ first\r\n"
    "   -- keep  this  line\r\n<c by hbc\r\nend"
)
LAYOUT = (
    "-- π 🧮  <= calc\r\ntheorem chain\r\n  let a, b, c ∈ ℝ\r\n  assume hab : a ≤ b\r\n"
    "  assume hbc : b < c\r\n  show a < c\r\nproof\r\n  calculation\r\n"
    "    a ≤ b  by hab  -- ≤ first\r\n   -- keep  this  line\r\n      < c  by hbc\r\nend"
)
OPEN = "-- 🧮 α\r\nlemma keep\r\nlet x:ℕ\r\nshow x=x\r\nproof\r\nby ?reason\r\nend\r\n"
OPEN_LAYOUT = "-- 🧮 α\r\nlemma keep\r\n  let x ∈ ℕ\r\n  show x = x\r\nproof\r\n  by ?reason\r\nend\r\n"


def examples(groups):
    return {f"{directory}/{name}.lath": (ROOT / directory / f"{name}.lath").read_bytes().decode()
            for directory, names in groups.items() for name in names}


def canonical(value):
    return json.dumps(value, ensure_ascii=False, allow_nan=False, separators=(",", ":"), sort_keys=True)


def meaning(source):
    """Compare the independent S01 graph up to source coordinates.

    Removing redundant parentheses can shorten syntax paths. Number nodes in
    preorder of creation and retain every mathematical edge, including uses
    of distinct assumptions with identical types and expressions in displays.
    """
    graph = export(source, unit="Main.lath")
    if graph["errors"] or not graph["nodes"]:
        raise AssertionError(graph["errors"])
    ids = {node["id"]: i for i, node in enumerate(graph["nodes"])}

    def resolve(value):
        if isinstance(value, list):
            return [resolve(x) for x in value]
        if isinstance(value, dict):
            return {k: resolve(v) for k, v in value.items() if k != "origin"}
        return ids.get(value, value)

    nodes = resolve(graph["nodes"])
    for row in nodes:
        if row["kind"] == "reason" and row["form"] == "automatic" and row["value"] == "auto":
            row["value"] = "automatic reasoning"
    edges = resolve([e for e in graph["edges"] if e["role"] != "origin"])
    protected = [(source.encode()[:t["span"][0]].count(b"\n"), t["kind"], t["text"])
                 for t in graph["tokens"] if t["kind"] in ("comment", "TEXT", "NL")]
    return nodes, edges, protected


def position(source, offset):
    """LSP zero-based UTF-16 coordinates from an original UTF-8 byte boundary."""
    prefix = source.encode()[:offset].decode()
    return {"line": prefix.count("\n"), "character": len(prefix.split("\n")[-1].encode("utf-16-le")) // 2}


def location(source, start, end):
    return {"start": position(source, start), "end": position(source, end)}


def read_frame(stream):
    line = stream.readline()
    if not line:
        return None
    headers = {}
    while line != b"\r\n":
        key, sep, value = line.removesuffix(b"\r\n").partition(b":")
        if not sep or not line.endswith(b"\r\n") or key.lower() in headers:
            raise AssertionError(("Invalid LSP header", line[:120]))
        headers[key.lower()] = value.strip()
        line = stream.readline()
    size = int(headers[b"content-length"])
    if not 0 < size <= 32 * 1024 * 1024:
        raise AssertionError(("Invalid LSP size", size))
    return stream.read(size)


@contextmanager
def channel(test, command, *args, with_process=False):
    """Read one bounded frame per exchange. No sleeps or idle-time assumptions."""
    pending = Queue()
    lsp = command in {"lsp", "dev"}
    with subprocess.Popen([BINARY, command, *args], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        def read():
            try:
                while True:
                    raw = read_frame(proc.stdout) if lsp else proc.stdout.readline()
                    if not raw:
                        break
                    pending.put(json.loads(raw, object_pairs_hook=unique))
            except Exception as exc:
                pending.put(exc)
            finally:
                pending.put(None)

        def send(*requests):
            for request in requests:
                body = canonical(request).encode()
                if lsp:
                    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
                else:
                    proc.stdin.write(body + b"\n")
            proc.stdin.flush()

        def receive():
            response = pending.get(timeout=900)
            if isinstance(response, Exception):
                raise response
            test.assertIsNotNone(response, "Unexpected end of protocol")
            if lsp:
                test.assertEqual(response["jsonrpc"], "2.0")
            return response

        reader = Thread(target=read, daemon=True)
        reader.start()
        try:
            yield (send, receive, proc) if with_process else (send, receive)
            proc.stdin.close()
            test.assertEqual(proc.wait(timeout=90), 0)
            test.assertEqual(proc.stderr.read(), b"")
            test.assertIsNone(pending.get(timeout=10), "Unexpected late reply")
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=30)
            reader.join(timeout=10)


class EditorTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.main = self.root / "Main.lath"

    def command(self, *args, status=0):
        before = snapshot(self.root)
        proc = subprocess.run([BINARY, *args], capture_output=True, cwd=ROOT, timeout=900)
        self.assertEqual(before, snapshot(self.root))
        self.assertEqual(proc.returncode, status, (args, proc.stderr[:500], proc.stdout[:500]))
        return proc

    def cli(self, *args, status=0):
        proc = self.command("format", *args, "--json", status=status)
        self.assertEqual(proc.stderr, b"")
        self.assertEqual(len(proc.stdout.splitlines()), 1)
        row = json.loads(proc.stdout, object_pairs_hook=unique)
        self.assertEqual((row["version"], row["command"], row["id"], row["exitCode"]),
                         (2, "format", None, status))
        service.ServiceTests.envelope(self, row)
        return row

    def formatted(self, row, source, unit, *, states=None, difference=False):
        status = int(difference)
        self.assertEqual((row["command"], row["exitCode"]), ("format", status), row["diagnostics"])
        self.assertIsNone(row["error"])
        self.assertEqual(row["revisions"][unit], digest(source))
        self.assertRegex(row["snapshot"], "^[0-9a-f]{64}$")
        self.assertEqual([d["code"] for d in row["diagnostics"]],
                         ["format.difference"] if difference else [])
        report = row["result"]
        text = report["text"]
        self.assertIsInstance(text, str)
        self.assertIs(report["verified"], False)
        self.assertIs(report["changed"], text != source)
        self.assertEqual((report["revision"], report["formattedRevision"]), (digest(source), digest(text)))
        self.assertEqual((report["state"], report["exitCode"]),
                         ("difference" if difference else "formatted", status))
        expected = meaning(source)
        self.assertEqual(expected, meaning(text))
        evidence = report["evidence"]
        for field in ("structure", "obligations", "comments", "prose", "lineEndings", "idempotent"):
            self.assertIs(evidence[field], True, field)
        proofs = evidence["proofs"]
        states = {unit: "verified"} if states is None else states
        self.assertTrue(states)
        self.assertCountEqual([r["id"] for r in proofs], states.keys())
        for proof in proofs:
            state = states[proof["id"]]
            self.assertEqual(proof["state"], state)
            self.assertIs(proof["verified"], state == "verified")
            for key in ("typed", "core", "audit"):
                self.assertIs(proof[key], True if state == "verified" else None)
            self.assertEqual(proof["before"], proof["after"])
            if state == "verified":
                self.assertRegex(proof["before"], "^[0-9a-f]{64}$")
                if proof["id"] == unit:
                    self.assertEqual(proof["sourceRevision"], digest(source))
                    self.assertEqual(proof["candidateRevision"], digest(text))
            else:
                self.assertIsNone(proof["before"])
        return text, {p["id"]: p["before"] for p in proofs}

    def verify(self, row, source, unit):
        """Independently validate every proof-bearing endpoint and its SHA-256."""
        self.assertEqual(row["exitCode"], 0, row["diagnostics"])
        self.assertEqual(row["revisions"], {unit: digest(source)})
        self.assertEqual(row["diagnostics"], [])
        proof = row["result"]
        service.ServiceTests.checked(self, proof)
        self.assertEqual(proof["revision"], digest(source))
        self.assertEqual(proof["obligations"], [])
        names = [r["name"] for r in meaning(source)[0] if r["kind"] == "declaration"]
        self.assertTrue(names)
        self.assertEqual(proof["emission"]["names"], names)
        self.assertEqual(proof["audit"]["policy"], {"foundation": sorted(ALLOWED), "additional": []})
        endpoints = []
        for stage in ("first", "second"):
            exchange = proof[stage]
            self.assertEqual(exchange["request"]["params"]["code"], proof["emission"]["code"])
            result = exchange["result"]
            self.assertEqual([r["name"] for r in result["declarations"]], names)
            validated = {k: v for k, v in result.items() if k != "closure"}
            self.assertIs(checked_result(validated, names, [], ALLOWED), validated)
            check_inventory(self, result, proof["audit"]["inventories"][stage])
            endpoints.append(digest(canonical({k: v for k, v in result.items() if k != "timingsNs"})))
        self.assertEqual(*endpoints)
        return endpoints[0]

    def test_public(self):
        originals, linked = examples(STANDALONE), examples(LINKED)
        paths = {str(path.relative_to(ROOT)) for base in ("examples", "benchmarks", "crates/lath/examples")
                 for path in (ROOT / base).rglob("*.lath")}
        self.assertEqual((len(originals), len(linked)), (22, 7))
        self.assertEqual(paths, originals.keys() | linked.keys())
        prior = {}
        # Independent process, workspace-free receipt and clean Lean commands
        # on each pass. Never hold the entire set of Lean replies in memory.
        for second in (False, True):
            with channel(self, "serve") as (send, receive):
                for index, (path, original) in enumerate(originals.items()):
                    unit = Path(path).name
                    source = prior[path][0] if second else original
                    params = {"source": source, "unit": unit}
                    send(frame("format", dict(params, check=second), identifier=index))
                    row = receive()
                    self.assertEqual(row["id"], index)
                    text, evidence = self.formatted(row, source, unit)
                    send(frame("verify", params, identifier=index + 100))
                    report = receive()
                    self.assertEqual(report["id"], index + 100)
                    self.assertEqual(report["snapshot"], row["snapshot"], path)
                    self.assertEqual(self.verify(report, source, unit), evidence[unit], path)
                    del report
                    if second:
                        self.assertEqual(text.encode(), source.encode(), path)
                        self.assertEqual((text, evidence), prior[path])
                        # Fresh formatting of the *original* must also be deterministic.
                        send(frame("format", dict(params, source=original), identifier=index + 200))
                        repeated = receive()
                        self.assertEqual(repeated["id"], index + 200)
                        self.assertEqual(self.formatted(repeated, original, unit), prior[path])
                    else:
                        prior[path] = (text, evidence)
                    print("A04 checked" if second else "A04 formatted", path, digest(text),
                          evidence[unit], flush=True)
        self.assertEqual(len(prior), 22)
        self.assertIn("calculation", prior["benchmarks/fixtures/explicit/larger.lath"][0])
        self.assertIn("case strict inequality hlt", prior["benchmarks/fixtures/explicit/split_bound.lath"][0])
        self.assertIn("case successor k ih", prior["benchmarks/fixtures/explicit/step_bound.lath"][0])
        algebra = prior["crates/lath/examples/explicit/algebra.lath"][0]
        for fragment in ("a * b", "a ≤ b", "P (x + 1)", "by Lean chosen"):
            self.assertIn(fragment, algebra)
        self.assertEqual(originals, examples(STANDALONE))

    def lock(self, root):
        p = subprocess.run([BINARY, "build", root, "--lock"], capture_output=True,
                           cwd=ROOT, timeout=900)
        self.assertEqual((p.returncode, p.stderr), (0, b""), p.stdout[:600])
        report = json.loads(p.stdout, object_pairs_hook=unique)
        self.assertIs(report["complete"], True)
        self.assertIs(report["verified"], False)
        self.assertEqual(report["lockSha256"], sha256((root / "lath.lock").read_bytes()).hexdigest())

    def linked(self, root, paths, expected):
        self.lock(root)
        outputs = {}
        for path in paths:
            source = (root / path).read_bytes().decode()
            row = self.cli(root / path, "--root", root)
            outputs[path] = self.formatted(row, source, path, states=expected)
        # Only the fixture author applies the complete set of returned edits.
        for path, (text, _) in outputs.items():
            (root / path).write_bytes(text.encode())
        self.lock(root)
        for path, (text, proofs) in outputs.items():
            row = self.cli(root / path, "--root", root, "--check")
            self.assertEqual(self.formatted(row, text, path, states=expected), (text, proofs))
            print("A04 linked", root.name, path, digest(text), len(proofs), flush=True)

    def test_project(self):
        fixtures = examples(LINKED)
        for name in ("Result", "Claims"):
            root = self.root / name
            root.mkdir()
            (root / "Base.lath").write_text(fixtures[f"{PAPER}/Base.lath"])
            (root / "Result.lath").write_text(fixtures[f"{PAPER}/{name}.lath"])
            config = MANIFEST
            states = {"Study.Base.next": "verified", "Study.Result.higher": "verified"}
            if name == "Result":
                book = canonical([1, "sources", [["Order", "A. Author, Order theory."]]])
                filename = f"sources.{digest(book)}.bib"
                (root / filename).write_text(book)
                config += f'\n[paper]\nbibliography = "{filename}"\n'
            else:
                states.update({"Study.Result." + key: state for key, state in {
                    "original": "axiom", "dependent": "rejected", "indirect": "rejected",
                    "trial": "conjecture", "openClaim": "incomplete", "localBound": "verified",
                }.items()})
            (root / "lath.toml").write_text(config)
            self.linked(root, ["Base.lath", "Result.lath"], states)

        root = self.root / "Study"
        root.mkdir()
        config = MANIFEST + "[dependencies]\n"
        states = {}
        for package, file, names in (
            ("Number", "Seed", "hidden step value next inner fixed twin"),
            ("Scale", "Base", "value increasing"),
        ):
            path = root / "vendor" / package
            path.mkdir(parents=True)
            (path / "lath.toml").write_text(MANIFEST.replace("Study", package))
            config += f'{package} = {{ path = "vendor/{package}", version = "1.0.0" }}\n'
            (path / f"{file}.lath").write_text(fixtures[f"{PROJECT}/{file}.lath"])
            expected = {f"{package}.Base.{key}": "verified" for key in names.split()}
            self.linked(path, [f"{file}.lath"], expected)
            states.update(expected)
        (root / "lath.toml").write_text(config)
        (root / "Notes").mkdir()
        (root / "Notes/Tools.lath").write_text(fixtures[f"{PROJECT}/Tools.lath"])
        (root / "Conclusion.lath").write_text(fixtures[f"{PROJECT}/Conclusion.lath"])
        states.update({f"Study.{name}": "verified" for name in
                       ("Draft.both", "Draft.selected", "Conclusion.conclusion", "Conclusion.reverse")})
        self.linked(root, ["Notes/Tools.lath", "Conclusion.lath"], states)

    def test_layout(self):
        self.main.write_bytes(CHAIN.encode())
        first = self.cli(self.main)
        text, proofs = self.formatted(first, CHAIN, self.main.name)
        self.assertEqual(text, LAYOUT)
        self.assertEqual(self.command("format", self.main).stdout, LAYOUT.encode())
        different = self.cli(self.main, "--check", status=1)
        self.assertEqual(first["snapshot"], different["snapshot"])
        self.assertEqual(self.formatted(different, CHAIN, self.main.name, difference=True), (text, proofs))
        self.main.write_bytes(LAYOUT.encode())
        stable = self.cli(self.main, "--check")
        self.assertNotEqual(first["snapshot"], stable["snapshot"])
        self.assertEqual(self.formatted(stable, LAYOUT, self.main.name), (text, proofs))

        cases = (
            ("lemma nested\nshow ∀ x ∈ ℝ,∀ y ∈ ℝ,x=x\nproof\ntake x\ntake y\nby reflexivity\nend\n",
             "lemma nested\n  show ∀ x : ℝ, ∀ y : ℝ, x = x\nproof\n  take x\n  take y\n  by reflexivity\nend\n"),
            ("lemma labels\nlet P:Prop\nassume calc:P\nshow P\nproof\nby calc\nend\n",
             "lemma labels\n  let P : Prop\n  assume calc : P\n  show P\nproof\n  by calc\nend\n"),
            ("lemma exchangeParts\nlet P,Q:Prop\nshow P ∧ Q → Q ∧ P\nproof\nby auto\nend\n",
             "lemma exchangeParts\n  let P, Q : Prop\n  show P ∧ Q → Q ∧ P\nproof\n  by automatic reasoning\nend\n"),
            (OPEN, OPEN_LAYOUT),
        )
        with channel(self, "editor") as (send, receive):
            for i, (source, expected) in enumerate(cases):
                state = "incomplete" if source == OPEN else "verified"
                send(frame("format", {"source": source, "unit": "Main.lath"}, identifier=i))
                row = receive()
                self.assertEqual(row["id"], i)
                actual, _ = self.formatted(row, source, "Main.lath", states={"Main.lath": state})
                self.assertEqual(actual.encode(), expected.encode())
            # The original regression uses an existing Lean name. Even when
            # local reasoning succeeds the kernel must accept the declaration.
            collision = cases[2][0].replace("exchangeParts", "flip")
            send(frame("format", {"source": collision, "unit": "Main.lath"}))
            rejected = receive()
            self.assertEqual(rejected["exitCode"], 2)
            self.assertEqual(rejected["error"]["code"], "format.unchecked")
            self.assertIsNone(rejected["result"])

    def test_rejections(self):
        valid = "lemma held\nlet x : ℕ\nassume h : x = x\nshow x = x\nproof\nby h\nend\n"
        for source, code in (
            (valid.replace("show x = x", "show x < x"), "proof.reason_type_mismatch"),
            (valid.replace("show x = x", "show x < = x"), "format.syntax"),
            (valid.replace("show x = x", "show x[0,0] = x[0,0]"), "format.syntax"),
            (valid.replace("show x = x", "show x ⊗ x = x"), "format.syntax"),
            (valid.replace("assume h", "assume x"), "scope.unbound"),
            (valid.replace("by h", "have x : x = x by h\nby h"), "scope.capture"),
            (valid.replace("assume h", "assume auto").replace("by h", "by auto"), "format.syntax"),
            *((valid.replace("assume h", "assume " + name).replace("by h", "by " + name),
               "format.ambiguous") for name in ("reflexivity", "symmetry")),
        ):
            self.main.write_bytes(source.encode())
            reply = self.cli(self.main, status=2)
            self.assertIsNone(reply["result"])
            self.assertEqual(reply["error"]["code"], code, reply["diagnostics"])
            self.assertEqual(reply["revisions"], {self.main.name: digest(source)})
            self.assertIn(code, [d["code"] for d in reply["diagnostics"]])
        self.main.write_text(valid)
        self.assertEqual(self.cli(self.main, "--write", status=2)["error"]["code"], "invalid_params")
        # A different comparison can leave the revised proof kernel-valid.
        # The independent graph and the frozen kernel baseline must still reject it.
        altered = CHAIN.replace("a<=b", "a<b")
        self.assertNotEqual(meaning(CHAIN), meaning(altered))
        with channel(self, "agent") as (send, receive):
            send(frame("compare", {"source": altered, "against": CHAIN}))
            result = receive()
            self.assertEqual(result["exitCode"], 1)
            self.assertEqual(result["result"]["first"]["result"]["status"], "accepted")
            self.assertIs(result["result"]["statementPreserved"], False)
            self.assertIs(result["result"]["verified"], False)
        manifest = self.root / "lath.toml"
        manifest.write_text(MANIFEST)
        self.assertEqual(self.cli(self.main, status=2)["error"]["code"], "package.lock_mismatch")
        self.lock(self.root)
        # The final hole must not hide the false intermediate assertion. The
        # formatter also checks linked siblings, without borrowing their spans.
        mixed = ("lemma gap\nlet x : ℕ\nassume h : x = x\nshow x = x\nproof\n"
                 "have bad : x < x by h\nby ?later\nend")
        self.main.write_text(mixed)
        issue = self.cli(self.main, status=2)
        self.assertIsNone(issue["result"])
        self.assertEqual(issue["error"]["code"], "proof.reason_type_mismatch")
        at = mixed.encode().index(b"by h") + len(b"by ")
        self.assertEqual(issue["error"]["span"], [at, at + 1])
        other = self.root / "Other.lath"
        other.write_text(valid)
        sibling = self.cli(other, "--root", self.root, status=2)
        self.assertIsNone(sibling["result"])
        self.assertEqual(sibling["error"]["code"], "proof.reason_type_mismatch")
        self.assertTrue(sibling["error"]["message"].startswith("Main.lath"))
        self.assertIsNone(sibling["diagnostics"][0]["span"])
        self.assertEqual(sibling["revisions"], {"Main.lath": digest(mixed), "Other.lath": digest(valid)})
        other.unlink()
        self.main.write_text(valid)
        manifest.write_text(MANIFEST + "# modified\n")
        self.assertEqual(self.cli(self.main, status=2)["error"]["code"], "package.lock_mismatch")
        manifest.write_text(MANIFEST + '[formatter]\nstyle = "unsafe"\n')
        self.assertIsNone(self.cli(self.main, status=2)["result"])

    def highlights(self, result, legend, fingerprint):
        self.assertEqual(result["resultId"], f"2:{fingerprint}")
        data = result["data"]
        self.assertTrue(all(type(n) is int and n >= 0 for n in data))
        self.assertEqual(len(data) % 5, 0)
        line = col = 0
        actual = []
        for i in range(0, len(data), 5):
            delta, start, width, kind, modifiers = data[i:i + 5]
            line += delta
            col = start if delta else col + start
            self.assertEqual(modifiers, 0)
            actual.append((line, col, width, legend[kind]))
        tokens = [t for t in export(OPEN, unit="Main")["tokens"] if t["kind"] not in ("space", "NL")]
        roles = ("comment keyword function keyword variable operator type keyword variable "
                 "operator variable keyword keyword parameter keyword").split()
        expected = []
        for token, role in zip(tokens, roles, strict=True):
            a, b = token["span"]
            p = position(OPEN, a)
            expected.append((p["line"], p["character"], position(OPEN, b)["character"] - p["character"], role))
        self.assertEqual(actual, expected)

    def test_lsp(self):
        # A CLI rendering of the same buffer supplies the issue and selector.
        # Leave the disk image untouched through all changes and through close.
        self.main.write_bytes(OPEN.encode())
        original = snapshot(self.root)
        verify = json.loads(self.command("verify", self.main, "--json", status=1).stdout,
                            object_pairs_hook=unique)
        inspect = json.loads(self.command("inspect", self.main, "keep", "s1", "--json").stdout,
                             object_pairs_hook=unique)
        self.assertEqual(inspect["snapshot"], verify["snapshot"])
        self.assertEqual(inspect["result"]["goal"], "x = x")
        self.assertEqual([d["code"] for d in verify["diagnostics"]], ["proof.hole"])
        uri = self.main.as_uri().replace("Main.lath", "%4Dain.lath")
        opts = {"insertSpaces": True, "tabSize": 2}
        status = "$/lath/status"
        publish = "textDocument/publishDiagnostics"
        log = "window/logMessage"

        def packet(method, ident=None, **kwargs):
            data = {"jsonrpc": "2.0", "params": kwargs, "method": method}
            if ident is not None:
                data["id"] = ident
            return data

        def doc(method, ident=None, **params):
            return packet("textDocument/" + method, ident, textDocument={"uri": uri}, **params)

        def change(version, *edits):
            return packet("textDocument/didChange", textDocument={"uri": uri, "version": version},
                          contentChanges=list(edits))

        def event(method):
            message = receive()
            self.assertEqual(message.get("method"), method, str(message)[:400])
            self.assertNotIn("id", message)
            return message["params"]

        def answer(ident, failure=None):
            message = receive()
            self.assertEqual(message.get("id"), ident, str(message)[:400])
            if failure is None:
                self.assertNotIn("error", message)
                return message["result"]
            self.assertNotIn("result", message)
            self.assertEqual(message["error"]["code"], failure)
            self.assertTrue(message["error"]["message"])

        def state(method, version, source, value):
            p = event(method)
            self.assertEqual((p["uri"], p["version"], p["state"]), (uri, version, value))
            self.assertIs(p["verified"], value == "verified")
            if source is None:
                self.assertIsNone(p["revision"])
                self.assertIsNone(p["snapshot"])
                self.assertTrue(p["identityReason"])
            else:
                self.assertEqual(p["unit"], "Main.lath")
                self.assertEqual(p["revision"], digest(source))
                self.assertRegex(p["snapshot"], "^[0-9a-f]{64}$")
            return p

        def checked(version, source, verdict, codes):
            states = [state(status, version, source, v) for v in ("unchecked", "checking", verdict)]
            result = state(publish, version, source, verdict)
            for item in states:
                self.assertEqual(item["snapshot"], result["snapshot"])
            for key in ("obligations", "declarations"):
                self.assertEqual(states[-1][key], result[key])
            self.assertEqual([d["code"] for d in result["diagnostics"]], codes)
            for item in result["diagnostics"]:
                data = item["data"]
                self.assertEqual(item["source"], "lath")
                self.assertEqual(item["severity"], 1)
                for key in ("revision", "snapshot", "version"):
                    self.assertEqual(data[key], result[key])
                self.assertEqual(data["message"], item["message"])
                self.assertEqual(data["code"], item["code"])
                self.assertEqual(item["range"], location(source, *data["span"]))
            return result

        with channel(self, "lsp") as (send, receive):
            send(packet("initialize", 1, capabilities={"general": {"positionEncodings": ["utf-16"]}}))
            caps = answer(1)["capabilities"]
            self.assertEqual(caps["positionEncoding"], "utf-16")
            self.assertEqual(caps["textDocumentSync"], {"openClose": True, "change": 2})
            for key in ("hoverProvider", "documentFormattingProvider"):
                self.assertIs(caps[key], True)
            tokens = caps["semanticTokensProvider"]
            self.assertIs(tokens["full"], True)
            self.assertEqual(tokens["legend"]["tokenModifiers"], [])
            # Enqueue requests while the initial valid manuscript is checking.
            # Consume the entire ordered transcript. A late diagnostic, token
            # response or edit from version 1 will fail the next expectation.
            send(packet("initialized"),
                 packet("textDocument/didOpen", textDocument={
                     "uri": uri, "languageId": "lath", "version": 1, "text": CHAIN}),
                 doc("formatting", "cancel", options=opts),
                 packet("$/cancelRequest", id="cancel"),
                 doc("formatting", 3, options=opts), change(2, {"text": OPEN}))
            state(status, 1, CHAIN, "unchecked")
            state(status, 1, CHAIN, "checking")
            answer("cancel", -32800)
            answer(3, -32801)
            draft = checked(2, OPEN, "incomplete", ["proof.hole"])
            self.assertEqual(draft["snapshot"], verify["snapshot"])
            self.assertEqual(draft["obligations"], verify["result"]["obligations"])
            self.assertEqual(len(draft["obligations"]), 1)
            issue, = draft["diagnostics"]
            self.assertEqual(issue["data"], dict(verify["diagnostics"][0], version=2,
                                                revision=digest(OPEN), snapshot=verify["snapshot"]))
            offset = OPEN.encode().index(b"?reason")
            self.assertEqual(issue["range"], location(OPEN, offset, offset + len(b"?reason")))

            send(doc("hover", 4, position=position(OPEN, offset + 1)))
            hover = answer(4)
            self.assertEqual(hover["contents"]["kind"], "plaintext")
            for label in ("keep s1", "x : ℕ", "Goal: x = x"):
                self.assertIn(label, hover["contents"]["value"])
            self.assertEqual(hover["range"], location(OPEN, offset - len(b"by "), offset + len(b"?reason")))
            data = hover["data"]
            self.assertIs(data["verified"], False)
            for key in ("version", "snapshot", "revision"):
                self.assertEqual(data[key], draft[key])
            for key, expected in (("step", "stepId"), ("goal", "typedGoal"), ("premises", "premises")):
                self.assertEqual(data[key], inspect["result"][expected])
            send(doc("semanticTokens/full", 5))
            self.highlights(answer(5), tokens["legend"]["tokenTypes"], draft["snapshot"])
            send(doc("formatting", 6, options=opts))
            self.assertEqual(answer(6), [{"range": location(OPEN, 0, len(OPEN.encode())), "newText": OPEN_LAYOUT}])

            # Apply two sequential UTF-16 edits. The first replaces a surrogate
            # pair, the second uses the coordinates of the resulting document.
            replaced = OPEN.replace("🧮", "𝔸 ≤ ℕ")
            valid = replaced.replace("?reason", "reflexivity")
            a = OPEN.encode().index("🧮".encode())
            b = replaced.encode().index(b"?reason")
            send(change(3, {"range": location(OPEN, a, a + 4), "rangeLength": 2, "text": "𝔸 ≤ ℕ"},
                        {"range": location(replaced, b, b + 7), "rangeLength": 7, "text": "reflexivity"}))
            passed = checked(3, valid, "verified", [])
            self.assertNotEqual(passed["snapshot"], draft["snapshot"])
            self.assertEqual(passed["obligations"], [])
            self.assertEqual([d["name"] for d in passed["declarations"]], ["keep"])
            send(change(2, {"text": OPEN}))
            self.assertIn("Stale", event(log)["message"])
            send(doc("formatting", 7, options=opts, snapshot=draft["snapshot"]))
            answer(7, -32801)
            split = {"line": 0, "character": 4}
            send(doc("hover", 8, position=split))
            answer(8, -32602)
            send(change(4, {"range": {"start": split, "end": split}, "text": "a"}))
            state(status, 4, None, "unavailable")
            self.assertEqual(state(publish, 4, None, "unavailable")["diagnostics"], [])
            self.assertIn("UTF-16", event(log)["message"])
            send(doc("formatting", 9, options=opts))
            answer(9, -32801)

            wrong = LAYOUT.replace("by hab", "by hbc")
            send(change(5, {"text": wrong}))
            rejected = checked(5, wrong, "rejected", ["proof.reason_type_mismatch"])
            problem, = rejected["diagnostics"]
            start = wrong.encode().index(b"by hbc") + len(b"by ")
            self.assertEqual(problem["range"], location(wrong, start, start + 3))
            send(doc("formatting", 10, options=opts))
            answer(10, -32803)
            # A lost version cannot authorize continued use of version 5.
            send(doc("didChange", contentChanges=[{"text": OPEN}]))
            state(status, 5, None, "unavailable")
            self.assertEqual(state(publish, 5, None, "unavailable")["diagnostics"], [])
            self.assertIn("version", event(log)["message"])
            send(doc("semanticTokens/full", "unsynchronized"))
            answer("unsynchronized", -32801)
            send(change(6, {"text": LAYOUT}))
            checked(6, LAYOUT, "verified", [])
            send(doc("formatting", 11, options=opts))
            self.assertEqual(answer(11), [])
            send(doc("didClose"))
            self.assertEqual(state(publish, 6, LAYOUT, "closed")["diagnostics"], [])
            send(doc("hover", 12, position=position(OPEN, offset)))
            answer(12, -32602)
            send(packet("shutdown", 13))
            self.assertIsNone(answer(13))
            send(packet("exit"))
        self.assertEqual(snapshot(self.root), original)
        print("A04 LSP UTF-16, six versions, cancellation, recovery and close")

    def test_rust_controls(self):
        expected = {
            "formatter::tests::public_manuscripts",
            "formatter::tests::roles_and_grouping",
            "formatter::tests::attachments_and_line_endings",
            "formatter::tests::branches_and_calculations",
            "formatter::tests::rejects_changed_material",
            "formatter::tests::invalid_or_excessive_input",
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
        }
        run = subprocess.run(["cargo", "test", "--locked", "--offline", "--lib", "--release",
                              "--features", "qualification", "--", "formatter::", "service::format::",
                              "service::lsp::", "--test-threads=1"],
                             cwd=ROOT, capture_output=True, text=True, timeout=1200)
        self.assertEqual(run.returncode, 0, run.stderr[-1200:] + run.stdout[-1500:])
        names = re.findall(r"^test (\S+) \.\.\. ok$", run.stdout, re.MULTILINE)
        self.assertCountEqual(names, expected)
        self.assertIn(f"{len(names)} passed; 0 failed; 0 ignored;", run.stdout)
        print("A04 Rust controls", *names)
