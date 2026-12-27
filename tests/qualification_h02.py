"""H02 • A scoped reason in the editor must agree with the checked CLI trial."""

from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tests import qualification_h01 as choices
from tests.qualification_editor import channel, location
from tests.qualification_modules import BINARY, snapshot, unique


PAPER = ("-- Proof 🧮 α\n" + choices.KEEP.replace(
    "by ?reason", "by ?reason   -- keep ?reason and ≤ 📐")).replace("\n", "\r\n")
TWO = PAPER + "\r\n" + choices.KEEP.replace(
    "lemma keep", "lemma again").replace("?reason", "?second").replace("\n", "\r\n")
CHAIN = ("theorem strict_bound\nlet a,b,c : ℝ\nassume hab : a ≤ b\nassume hbc : b < c\n"
         "show a < c\nproof\ncalculation\n  a ≤ b  by ?first\n    < c  by ?last\nend\n")
PUBLISH = "textDocument/publishDiagnostics"
STATUS = "$/lath/status"


def packet(method, number=None, **params):
    result = dict(jsonrpc="2.0", method=method, params=params)
    if number is not None:
        result["id"] = number
    return result


def span(source, token):
    start = source.encode().index(token.encode())
    return location(source, start, start + len(token.encode()))


class ReasonActions(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.path = self.root / "Main.lath"
        self.uri = self.path.as_uri().replace("Main.lath", "%4Dain.lath")

    def cli(self, command, *args, status=0):
        original = snapshot(self.root)
        proc = subprocess.run([BINARY, command, self.path, *args, "--json"], cwd=choices.ROOT,
                              capture_output=True, timeout=600)
        self.assertEqual(snapshot(self.root), original)
        self.assertEqual((proc.returncode, proc.stderr), (status, b""), proc.stdout[:350])
        record = json.loads(proc.stdout, object_pairs_hook=unique)
        self.assertEqual(record["exitCode"], status)
        self.assertIsNone(record["error"])
        return record

    def answer(self, number, error=None):
        message = self.receive()
        self.assertEqual(message.get("id"), number, str(message)[:300])
        if error is not None:
            self.assertNotIn("result", message)
            self.assertEqual(message["error"]["code"], error)
            return None
        self.assertNotIn("error", message)
        return message["result"]

    def event(self, kind):
        item = self.receive()
        self.assertEqual(item.get("method"), kind, str(item)[:300])
        self.assertNotIn("id", item)
        self.assertEqual(item["params"]["uri"], self.uri)
        return item["params"]

    def checked(self, source, version, holes):
        state = "incomplete" if holes else "verified"
        progress = []
        for expected, kind in (("unchecked", STATUS), ("checking", STATUS),
                               (state, STATUS), (state, PUBLISH)):
            item = self.event(kind)
            self.assertEqual((item["unit"], item["version"], item["state"]),
                             ("Main.lath", version, expected))
            self.assertEqual(item["revision"], choices.digest(source))
            self.assertIs(item["verified"], expected == "verified")
            progress.append(item)
        self.assertEqual(len({r["snapshot"] for r in progress}), 1)
        terminal, diagnostics = progress[-2:]
        self.assertEqual(terminal["obligations"], diagnostics["obligations"])
        self.assertEqual([h["name"] for h in terminal["obligations"]], holes)
        self.assertEqual([d["code"] for d in diagnostics["diagnostics"]], ["proof.hole"] * len(holes))
        self.assertEqual([d["range"] for d in diagnostics["diagnostics"]],
                         [span(source, token) for token in holes])
        return diagnostics

    def open(self, source):
        return packet("textDocument/didOpen", textDocument=dict(
            uri=self.uri, languageId="lath", text=source, version=1))

    def update(self, version, change):
        return packet("textDocument/didChange", textDocument=dict(uri=self.uri, version=version),
                      contentChanges=[change])

    @contextmanager
    def editor(self, source, holes):
        original = snapshot(self.root)
        with channel(self, "lsp") as (self.send, self.receive):
            caps = {"textDocument": {"codeAction": {
                "dataSupport": True, "resolveSupport": {"properties": ["edit"]}}},
                "workspace": {"workspaceEdit": {"documentChanges": True}}}
            self.send(packet("initialize", 1, capabilities=caps))
            self.assertEqual(self.answer(1)["capabilities"]["codeActionProvider"],
                             {"codeActionKinds": ["quickfix"], "resolveProvider": True})
            self.send(packet("initialized"), self.open(source))
            yield self.checked(source, 1, holes)
            self.send(packet("shutdown", "end"))
            self.assertIsNone(self.answer("end"))
            self.send(packet("exit"))
        self.assertEqual(snapshot(self.root), original)

    def menu(self, source, token="?reason", *, region=None, only="quickfix", error=None):
        self.send(packet("textDocument/codeAction", "menu", textDocument={"uri": self.uri},
                         range=region or span(source, token),
                         context=dict(diagnostics=[], only=[only])))
        return self.answer("menu", error)

    def resolve(self, selected, error=None):
        self.send(packet("codeAction/resolve", "resolve", **selected))
        result = self.answer("resolve", error)
        if error is not None:
            return None
        edit = result.pop("edit")
        self.assertEqual(result, selected)
        return edit

    def accept(self, selected, source, version, token, reason, remaining):
        edit = self.resolve(selected)
        expected = {"range": span(source, token), "newText": reason}
        self.assertEqual(edit, {"documentChanges": [{
            "textDocument": {"uri": self.uri, "version": version}, "edits": [expected]}]})
        changed = source.replace(token, reason, 1)
        self.send(self.update(version + 1, dict(range=expected["range"],
                                                rangeLength=len(token), text=reason)))
        return self.checked(changed, version + 1, remaining)

    def test_checked_second_premise(self):
        self.path.write_bytes(PAPER.encode())
        found = self.cli("search", "keep", "?reason")
        h, k = found["result"]["candidates"]
        self.assertEqual([h["name"], k["name"]], ["h", "k"])
        trial = self.cli("prove", "keep", "?reason", "--candidate", k["candidateId"],
                         "--revision", choices.digest(PAPER))
        self.assertEqual(trial["snapshot"], found["snapshot"])
        result = trial["result"]
        changed = PAPER.replace("?reason", "k", 1)
        self.assertEqual(result["source"], changed)
        self.assertIs(result["applied"], False)
        self.assertIs(result["verified"], True)
        self.assertEqual(result["candidate"], k)
        self.assertEqual(result["diff"]["after"], "k")
        with self.editor(PAPER, ["?reason"]) as initial:
            self.assertEqual(found["snapshot"], initial["snapshot"])
            actions = self.menu(PAPER)
            self.assertEqual([a["title"] for a in actions],
                             ["Replace ?reason with h", "Replace ?reason with k"])
            for action, row in zip(actions, (h, k), strict=True):
                self.assertEqual(set(action), {"kind", "title", "data"})
                self.assertEqual(action["kind"], "quickfix")
                data = action["data"]
                self.assertEqual(data["candidateId"], row["candidateId"])
                self.assertEqual(data["range"], location(PAPER, *result["diff"]["span"]))
                self.assertEqual(data["snapshot"], found["snapshot"])
                self.assertEqual(data["revision"], choices.digest(PAPER))
            cursor = span(PAPER, "?reason")["start"]
            self.assertEqual(actions, self.menu(PAPER, region=dict(start=cursor, end=cursor)))
            self.assertEqual(self.menu(PAPER, only="source"), [])
            self.assertEqual(self.menu(PAPER, region=span(PAPER, "keep ?reason")), [])
            middle = {"line": 0, "character": 10}  # inside the abacus surrogate pair
            self.menu(PAPER, region=dict(start=middle, end=middle), error=-32602)
            checked = self.accept(actions[1], PAPER, 1, "?reason", "k", [])
            self.resolve(actions[0], -32801)
            self.assertEqual(self.menu(changed), [])  # only the comment still contains ?reason

        self.assertEqual(self.path.read_bytes(), PAPER.encode())
        self.path.write_bytes(changed.encode())
        verify = self.cli("verify")
        self.assertEqual((checked["snapshot"], checked["revision"]),
                         (verify["snapshot"], result["after"]["revision"]))
        for phase in ("first", "second"):
            endpoint = result["after"][phase]["result"]
            self.assertEqual(endpoint["declarations"], verify["result"][phase]["result"]["declarations"])
            [theorem] = endpoint["declarations"]
            self.assertEqual(theorem["axioms"], [])
            graph = theorem["bodyExpr"]
            node = graph["nodes"][graph["root"]]
            for binder in ("P", "h", "k"):
                self.assertEqual((node["kind"], node["name"]), ("lambda", binder))
                node = graph["nodes"][node["body"]]
            self.assertEqual(node, {"kind": "bvar", "index": 0})
        print("  second binder checked twice", k["candidateId"], checked["revision"], flush=True)

    def test_other_holes_stay_open(self):
        self.path.write_bytes(TWO.encode())
        with self.editor(TWO, ["?reason", "?second"]):
            h, k = self.menu(TWO)
            self.assertNotEqual(h["data"]["candidateId"], k["data"]["candidateId"])
            self.assertEqual(self.menu(TWO, "?second")[0]["data"]["declaration"], "again")
            remaining = self.accept(k, TWO, 1, "?reason", "k", ["?second"])
        trial = self.cli("prove", "keep", "?reason", "--candidate", k["data"]["candidateId"],
                         status=1)["result"]
        self.assertIs(trial["verified"], False)
        self.assertEqual(remaining["revision"], choices.digest(trial["source"]))
        self.assertEqual(trial["source"], TWO.replace("?reason", "k", 1))
        self.assertEqual(trial["state"], "incomplete")
        [issue] = trial["diagnostics"]
        self.assertEqual(issue["declaration"], "again")
        self.assertEqual(remaining["diagnostics"][0]["range"], location(trial["source"], *issue["span"]))
        audit = trial["stepAudit"]
        self.assertIs(audit["verified"], True)
        self.assertEqual(audit["source"],
                         "theorem keep\nlet P : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby k\nend\n")
        self.assertIs(audit["report"]["audit"]["audited"], True)
        self.assertEqual(audit["revision"], remaining["revision"])
        print("  single-step audit", audit["report"]["revision"], "remaining again.s1", flush=True)

    def test_calculation_and_partial_suggestions(self):
        # An unsaved calculation has two independent holes in one declaration.
        self.path.write_text("unrelated text\n")
        with self.editor(CHAIN, ["?first", "?last"]):
            options = self.menu(CHAIN, "?first")
            first = next(a for a in options if a["title"] == "Replace ?first with hab")
            self.accept(first, CHAIN, 1, "?first", "hab", ["?last"])
            source = CHAIN.replace("?first", "hab")
            last = next(a for a in self.menu(source, "?last") if a["title"] == "Replace ?last with hbc")
            self.accept(last, source, 2, "?last", "hbc", [])
            self.send(self.update(4, {"text": choices.CHAIN}))
            self.checked(choices.CHAIN, 4, ["?reason"])
            options = self.menu(choices.CHAIN)
            # The bounded derivation carries both operands. Its reviewed
            # spelling is the same as a CLI replay of that derivation.
            self.assertEqual([a["title"] for a in options], ["Replace ?reason with automatic reasoning"])
            self.accept(options[0], choices.CHAIN, 4, "?reason", "automatic reasoning", [])
            blocked = choices.CHAIN.replace("assume k : b < c\n", "")
            self.send(self.update(6, {"text": blocked}))
            self.checked(blocked, 6, ["?reason"])
            self.assertEqual(self.menu(blocked), [])

    def test_stale_cancelled_and_forged(self):
        self.path.write_bytes(PAPER.encode())
        deleted = PAPER.replace("  assume k : P\r\n", "")
        with self.editor(PAPER, ["?reason"]):
            _, action = self.menu(PAPER)
            injected = dict(action, edit={"changes": {self.uri: []}})
            self.resolve(injected, -32602)
            injected = dict(action, command={"command": "unused"})
            self.resolve(injected, -32602)
            wrong = deepcopy(action)
            wrong["data"]["candidateId"] = "a" * 64
            self.resolve(wrong, -32803)
            self.resolve(dict(action, title="Replace ?reason with h"), -32602)
            self.send(packet("codeAction/resolve", "cancel", **action),
                      packet("$/cancelRequest", id="cancel"))
            self.answer("cancel", -32800)
            self.send(packet("codeAction/resolve", "late", **action),
                      self.update(2, {"text": deleted}))
            self.answer("late", -32801)
            self.checked(deleted, 2, ["?reason"])
            self.resolve(action, -32801)
            self.assertEqual([a["title"] for a in self.menu(deleted)], ["Replace ?reason with h"])
            self.send(packet("textDocument/didClose", textDocument={"uri": self.uri}))
            self.assertEqual(self.event(PUBLISH)["state"], "closed")
            self.resolve(action, -32801)
            self.send(self.open(PAPER))
            self.checked(PAPER, 1, ["?reason"])
            self.resolve(action, -32801)
            fresh = self.menu(PAPER)[1]
            self.assertNotEqual(fresh["data"]["generation"], action["data"]["generation"])
            self.assertEqual(fresh["data"]["candidateId"], action["data"]["candidateId"])
            self.accept(fresh, PAPER, 1, "?reason", "k", [])
