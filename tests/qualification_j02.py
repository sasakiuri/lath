"""J02. Overlay dependency and root sources in a live locked LSP session."""

from tests.qualification_j01 import PATHS, PUBLISH, ProjectCase, packet, revision, snapshot
from tests.qualification_packages import BASE, ORDER, diamond


def shifted(location):
    return dict(location, range={key: dict(pos, line=pos["line"] + 1)
                                 for key, pos in location["range"].items()})


class Buffers(ProjectCase):
    def change(self, file, version, *changes):
        return packet("textDocument/didChange", textDocument=dict(uri=self.uris[file], version=version),
                      contentChanges=list(changes))

    def replace(self, file, version, source):
        self.send(self.change(file, version, {"text": source}))
        p = self.until_published(self.uris[file])
        self.assertEqual((p["version"], p["revision"]), (version, revision(source)))
        return p

    def close(self, file):
        self.send(packet("textDocument/didClose", textDocument={"uri": self.uris[file]}))
        event = self.receive()
        self.assertEqual(event["method"], PUBLISH)
        self.assertEqual(event["params"]["state"], "closed")
        self.assertEqual(event["params"]["diagnostics"], [])

    def test_two_buffers(self):
        self.lock()
        with self.session():
            baseline = self.opened_status(3)["snapshot"]
            self.opened_status(2)
            self.opened_status(0)
            selected = self.loc(3, 7, "Draft.selected")
            fixed = self.loc(2, 13, "fixed")
            fixed_name = self.loc(0, 16, "fixed")
            seed, draft = self.files[PATHS[0]], self.files[PATHS[2]]
            first = "-- 🧮\n" + seed.replace("by inner", "by ?reason")
            zero = {"line": 0, "character": 0}
            self.send(self.change(0, 2, {"range": self.loc(0, 19, "inner")["range"], "text": "?reason"},
                                  {"range": {"start": zero, "end": zero}, "text": "-- 🧮\n"}))
            state = self.until_published(self.uris[0])
            self.assertEqual((state["revision"], state["state"]), (revision(first), "incomplete"))
            [hole] = [d for d in state["diagnostics"] if d["code"] == "proof.hole"]
            self.assertEqual(hole["range"]["start"]["line"], 20)
            self.assertNotEqual(state["snapshot"], baseline)
            self.ask("definition", fixed, failure=-32801, snapshot=baseline)
            self.assertEqual(self.ask("definition", fixed), shifted(fixed_name))
            second = "-- new draft\r\n" + draft.replace("by fixed", "by twin")
            both = self.replace(2, 2, second)
            self.assertEqual(len({baseline, state["snapshot"], both["snapshot"]}), 3)
            self.assertEqual(self.ask("definition", selected), shifted(self.loc(2, 10, "selected")))
            self.assertEqual(self.ask("definition", shifted(fixed)), shifted(self.loc(0, 22, "twin")))
            self.assertEqual(self.ask("hover", selected)["data"]["snapshot"], both["snapshot"])
            self.assertEqual(snapshot(self.root), self.original)
            undo = self.replace(2, 3, draft)
            self.assertEqual(undo["snapshot"], state["snapshot"])
            self.assertEqual(self.ask("definition", fixed), shifted(fixed_name))
            self.close(0)
            self.until_published(self.uris[2])
            self.assertEqual(self.ask("definition", fixed, snapshot=baseline), fixed_name)
            self.assertEqual(self.ask("hover", selected)["data"]["snapshot"], baseline)
        self.assertEqual(snapshot(self.root), self.original)

    def test_recovery(self):
        self.lock()
        with self.session():
            baseline = self.opened_status(3)["snapshot"]
            draft = self.files[PATHS[2]]
            selected = self.loc(3, 7, "Draft.selected")
            # Opening with unsaved text is an overlay from the first notification.
            unsaved = self.opened_status(2, "-- test\r\n" + draft)
            self.assertNotEqual(unsaved["snapshot"], baseline)
            self.assertEqual(self.ask("definition", selected), shifted(self.loc(2, 10, "selected")))
            broken = self.replace(2, 2, "theorem incomplete\r\n")
            self.assertEqual(broken["state"], "unavailable")
            self.assertTrue(broken["diagnostics"])
            self.ask("definition", selected, failure=-32803)
            self.assertEqual(self.replace(2, 3, draft)["snapshot"], baseline)
            self.send(self.change(2, 4, {"range": {}, "text": "bad"}))
            failed = self.until_published(self.uris[2])
            self.assertEqual(failed["state"], "unavailable")
            self.assertIsNone(failed["snapshot"])
            self.assertEqual(self.receive()["method"], "window/logMessage")
            self.ask("hover", selected, failure=-32801)
            self.assertEqual(self.replace(2, 5, draft)["snapshot"], baseline)
            self.assertEqual(self.ask("definition", selected), self.loc(2, 10, "selected"))
        self.assertEqual(snapshot(self.root), self.original)

    def test_duplicate_package(self):
        self.files = diamond()
        self.lock()
        name = f"{ORDER}/{BASE}/Seed.lath"
        self.uris[0] = (self.root / name).as_uri()
        with self.session():
            self.opened_status(0, self.files[name])
            self.send(self.change(0, 2, {"text": self.files[name].replace("+ 1", "+ 2")}))
            failed = self.until_published(self.uris[0])
            self.assertIsNone(failed["snapshot"])
            self.assertEqual(failed["state"], "unavailable")
            self.assertIn("shared package", failed["identityReason"])
            self.assertEqual(self.receive()["method"], "window/logMessage")
        self.assertEqual(snapshot(self.root), self.original)
