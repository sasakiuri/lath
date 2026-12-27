"""J01. Navigate the public four-file manuscript through a real LSP client."""

from contextlib import contextmanager
import hashlib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tests.qualification_editor import channel, location
from tests.qualification_modules import BINARY, snapshot
from tests.qualification_project_conversion import PATHS, inputs


STATUS = "$/lath/status"
PUBLISH = "textDocument/publishDiagnostics"


def packet(method, ident=None, **params):
    msg = dict(jsonrpc="2.0", method=method, params=params)
    if ident is not None:
        msg["id"] = ident
    return msg


def write(root, files):
    for name, text in files.items():
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(text if isinstance(text, bytes) else text.encode())


def revision(text):
    return hashlib.sha256(text.encode()).hexdigest()


class ProjectCase(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory())) / "Study α #1%"
        self.files = inputs()
        self.uris = [(self.root / name).as_uri() for name in PATHS]
        self.counter = 0
        self.events = []

    def lock(self):
        write(self.root, self.files)
        p = subprocess.run([BINARY, "build", self.root, "--lock"], capture_output=True, timeout=120)
        self.assertEqual((p.returncode, p.stderr), (0, b""), p.stdout[:500])
        self.original = snapshot(self.root)

    def answer(self, ident, failure=None):
        msg = self.receive()
        self.assertEqual(msg.get("id"), ident, str(msg)[:500])
        if failure is not None:
            self.assertNotIn("result", msg)
            self.assertEqual(msg["error"]["code"], failure, msg)
            return None
        self.assertNotIn("error", msg)
        return msg["result"]

    def call(self, method, failure=None, **params):
        self.counter += 1
        self.send(packet(method, self.counter, **params))
        return self.answer(self.counter, failure)

    @contextmanager
    def session(self, project=True):
        args = ("--root", self.root) if project else ()
        with channel(self, "lsp", *args) as (self.send, self.receive):
            # Even in project mode the client may neither select nor switch the root.
            uri = self.root.parent.as_uri() if project else self.root.as_uri()
            reply = self.call("initialize", capabilities={}, rootUri=uri,
                              initializationOptions={"root": str(self.root)})
            self.capabilities = capabilities = reply["capabilities"]
            self.assertEqual(capabilities["positionEncoding"], "utf-16")
            self.assertIs(capabilities["hoverProvider"], True)
            for capability in ("definitionProvider", "referencesProvider"):
                self.assertIs(capabilities.get(capability, False), project)
            self.assertEqual("codeActionProvider" in capabilities, not project)
            self.send(packet("initialized"))
            yield
            self.assertIsNone(self.call("shutdown"))
            self.send(packet("exit"))

    def opened(self, index, source=None):
        uri = self.uris[index]
        text = self.files[PATHS[index]] if source is None else source
        return packet("textDocument/didOpen", textDocument=dict(uri=uri, version=1,
                                                                languageId="lath", text=text))

    def until_published(self, uri):
        for _ in range(128):
            msg = self.receive()
            self.assertIn(msg.get("method"), (STATUS, PUBLISH), str(msg)[:500])
            p = msg["params"]
            self.events.append((msg["method"], p))
            self.assertIs(p["verified"], p["state"] == "verified")
            if msg["method"] == PUBLISH and p["uri"] == uri:
                return p
        self.fail("Missing diagnostics")

    def opened_status(self, index, source=None):
        self.send(self.opened(index, source))
        p = self.until_published(self.uris[index])
        self.assertEqual(p["revision"], revision(self.files[PATHS[index]] if source is None else source))
        self.assertRegex(p["snapshot"], r"^[a-f0-9]{64}$")
        self.assertEqual(p["version"], 1)
        return p

    def loc(self, index, line, word, last=False):
        # Count source bytes independently of every linked or editor span.
        source = self.files[PATHS[index]]
        lines = source.splitlines(keepends=True)
        raw = lines[line].encode()
        offset = raw.rindex(word.encode()) if last else raw.index(word.encode())
        start = len("".join(lines[:line]).encode()) + offset
        return {"uri": self.uris[index], "range": location(source, start, start + len(word.encode()))}

    def ask(self, method, loc, delta=0, failure=None, **params):
        cursor = loc["range"]["start"].copy()
        cursor["character"] += delta
        return self.call("textDocument/" + method, failure, textDocument={"uri": loc["uri"]},
                         position=cursor, **params)

    def references(self, loc, include=False):
        return self.ask("references", loc, context={"includeDeclaration": include})

    def assert_locations(self, actual, expected):
        def order(item):
            start = item["range"]["start"]
            return item["uri"], start["line"], start["character"]
        self.assertEqual(actual, sorted(expected, key=order))

class Navigation(ProjectCase):
    def test_follow_proof(self):
        self.lock()
        with self.session():
            conclusion = self.opened_status(3)
            self.assertEqual((conclusion["mode"], conclusion["unit"]), ("project", PATHS[3]))
            use = self.loc(3, 7, "Draft.selected")
            selected = self.loc(2, 10, "selected")
            # Neither imported document is open yet.
            self.assertEqual(self.ask("definition", use, 8), selected)
            self.assert_locations(self.references(use), [self.loc(3, 3, "Draft.selected"), use])
            hover = self.ask("hover", use, 1)
            self.assertEqual(hover["range"], use["range"])
            self.assertEqual(hover["contents"]["kind"], "plaintext")
            self.assertIn("theorem Study.Draft.selected", hover["contents"]["value"])
            self.assertIn("show Number.Base.value = Number.Base.value", hover["contents"]["value"])
            self.assertEqual(hover["data"]["identity"], "Study.Draft.selected")
            self.assertEqual(hover["data"]["snapshot"], conclusion["snapshot"])
            self.assertEqual(hover["data"]["revision"], conclusion["revision"])
            self.assertIs(hover["data"]["exported"], True)
            draft = self.opened_status(2)
            self.assertEqual(draft["snapshot"], conclusion["snapshot"])
            self.assertEqual(draft["unit"], PATHS[2])
            fixed = self.loc(2, 13, "fixed")
            target = self.loc(0, 16, "fixed")
            self.assertEqual(self.ask("definition", fixed), target)
            self.assert_locations(self.references(fixed, True), [fixed, target])
            details = self.ask("hover", fixed, 1)
            self.assertEqual(details["data"]["identity"], "Number.Base.fixed")
            self.assertNotIn("inner", str(details))
            self.assertNotIn("hidden", str(details))
            self.assertIsNone(self.ask("definition", fixed, len("fixed")))
            self.ask("definition", fixed, failure=-32801, snapshot="0" * 64)
            self.ask("hover", fixed, failure=-32801, revision=conclusion["revision"])
            self.ask("references", fixed, failure=-32602, context={"includeDeclaration": 1})
            self.ask("declaration", fixed, failure=-32601)
        self.assertEqual(snapshot(self.root), self.original)

    def test_qualified_values(self):
        # The supplementary code point is in a comment. Both references on
        # the following CRLF line are preceded by the three-byte type ℕ.
        self.files[PATHS[2]] = self.files[PATHS[2]].replace("-- The", "-- 🧮 The")
        self.lock()
        with self.session():
            self.opened_status(2)
            self.opened_status(0)
            number, scale = (self.loc(2, 9, prefix + ".Base.value") for prefix in ("Number", "Scale"))
            n, s = self.loc(0, 7, "value"), self.loc(1, 0, "value")
            self.assertEqual(self.ask("definition", number, 14), n)
            self.assertEqual(self.ask("definition", scale, 14), s)
            self.assertEqual(self.ask("definition", n), n)
            self.assertEqual(self.ask("hover", number)["data"]["identity"], "Number.Base.value")
            self.assertEqual(self.ask("hover", scale)["data"]["identity"], "Scale.Base.value")
            places = [self.loc(0, 8, "value"), self.loc(2, 7, "Number.Base.value"), number]
            for file, line in [(0, 11), (0, 17), (0, 23), (2, 11), (3, 5)]:
                word = "Number.Base.value" if file else "value"
                places.extend([self.loc(file, line, word), self.loc(file, line, word, True)])
            self.assertEqual(len(places), 13)
            self.assert_locations(self.references(number), places)
            self.assert_locations(self.references(n, True), places + [n])
            self.assert_locations(self.references(scale), [scale])
            self.assert_locations(self.references(scale, True), [scale, s])
            for line in (5, 8):
                text = self.loc(2, line, "value")
                self.assertIsNone(self.ask("hover", text))
                self.assertIsNone(self.ask("definition", text))
                self.assertEqual(self.references(text), [])
            self.ask("definition", self.loc(2, 8, "🧮"), 1, failure=-32602)
            # A private proof is navigable only within its own module.
            inner, direct = self.loc(0, 10, "inner"), self.loc(0, 19, "inner")
            self.assertEqual(self.ask("definition", direct), inner)
            self.assert_locations(self.references(inner, True), [direct, inner])
            private = self.ask("hover", direct)["data"]
            self.assertEqual((private["visibility"], private["exported"]), ("private", False))
        self.assertEqual(snapshot(self.root), self.original)

    def test_isolation(self):
        self.lock()
        with self.session(project=False):
            # The real URI, initialization options and on-disk project confer no authority.
            status = self.opened_status(3, "-- standalone\n")
            self.assertEqual((status["mode"], status["unit"]), ("standalone", "Conclusion.lath"))
            for method in ("definition", "references"):
                self.ask(method, self.loc(3, 7, "Draft.selected"), failure=-32601)
        with self.session():
            self.opened_status(3)
            for uri in (self.root.parent.as_uri() + "/Conclusion.lath",
                        self.uris[3].replace("Conclusion", "%43onclusion"),
                        self.uris[3] + "?query", "untitled:Conclusion.lath"):
                msg = self.opened(3)
                msg["params"]["textDocument"]["uri"] = uri
                self.send(msg)
                self.assertEqual(self.receive()["method"], "window/logMessage")
                self.call("textDocument/definition", -32602, textDocument={"uri": uri},
                          position={"line": 7, "character": 6})
            self.assertEqual(self.ask("definition", self.loc(3, 7, "Draft.selected")),
                             self.loc(2, 10, "selected"))
        self.assertEqual(snapshot(self.root), self.original)

    def test_stale_input(self):
        self.lock()
        with self.session():
            self.opened_status(2)
            self.opened_status(3)
            fixed = self.loc(2, 13, "fixed")
            self.assertEqual(self.ask("definition", fixed), self.loc(0, 16, "fixed"))
            # A matching content hash cannot authorize a replaced dependency.
            seed = self.root / PATHS[0]
            replacement = self.root.parent / "copy"
            replacement.write_bytes(seed.read_bytes())
            replacement.replace(seed)
            self.ask("definition", fixed, failure=-32801)
            self.ask("references", self.loc(3, 7, "Draft.selected"), failure=-32801,
                     context={"includeDeclaration": False})
        # Changing just the pinned lock must also retire an open project.
        with self.session():
            self.opened_status(3)
            (self.root / "lath.lock").write_bytes(b"{}\n")
            self.ask("hover", self.loc(3, 7, "Draft.selected"), failure=-32801)
        self.reject_project("package.lock_mismatch")

    def reject_project(self, reason):
        before = snapshot(self.root)
        p = subprocess.run([BINARY, "lsp", "--root", self.root], input=b"", capture_output=True,
                           timeout=120)
        self.assertEqual((p.returncode, p.stdout), (2, b""), p.stderr)
        self.assertIn(reason, p.stderr.decode())
        self.assertEqual(snapshot(self.root), before)

    def test_visibility(self):
        self.lock()
        # An explicit qualification cannot escape either form of module hiding.
        for label in ("hidden", "step"):
            source = self.files[PATHS[2]].replace("Number.Base.value", "Number.Base." + label)
            write(self.root, {PATHS[2]: source})
            self.reject_project("module.private")
