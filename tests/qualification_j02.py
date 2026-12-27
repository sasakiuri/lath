"""J02. Overlay dependency and root sources in a live locked LSP session."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from tests.qualification_j01 import BINARY, PATHS, PUBLISH, ProjectCase, packet, revision, snapshot, write
from tests.qualification_modules import unique
from tests.qualification_project_conversion import DECLARATIONS, NAMES
from tests.qualification_packages import BASE, ORDER, diamond


def shifted(location):
    return dict(location, range={key: dict(pos, line=pos["line"] + 1)
                                 for key, pos in location["range"].items()})


class BufferCase(ProjectCase):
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


class Buffers(BufferCase):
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
            self.assertIsInstance(hole["message"], str)
            self.assertTrue(hole["message"])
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


FIXED = "Number.Base.fixed"
SELECTED = "Study.Draft.selected"
CONCLUSION = "Study.Conclusion.conclusion"
BOTH = "Study.Draft.both"
VALUE = "Number.Base.value"
CHAIN = [FIXED, SELECTED, CONCLUSION]


class Impact(BufferCase):
    def clean(self, files, missing=(), removed=()):
        """Run the one-shot verifier on separately written bytes and a fresh lock."""
        with TemporaryDirectory() as name:
            root = Path(name)
            write(root, files)
            p = subprocess.run([BINARY, "build", root, "--lock"], capture_output=True, timeout=120)
            self.assertEqual((p.returncode, p.stderr), (0, b""), p.stdout[:500])
            before = snapshot(root)
            p = subprocess.run([BINARY, "verify", root, "--json"], capture_output=True, timeout=900)
            self.assertEqual((p.returncode, p.stderr), (int(bool(missing)), b""), p.stdout[:500])
            self.assertEqual(before, snapshot(root))
            result = json.loads(p.stdout, object_pairs_hook=unique)["result"]
            self.assertIs(result["verified"], not missing)
            reviewed = {c["id"]: c for c in result["summary"]["verification"]["declarations"]}
            self.assertEqual(set(reviewed), set(NAMES) - set(removed))
            # The expected declarations and rejected subset are specified by hand.
            for key, item in reviewed.items():
                self.assertIs(item["verified"], key not in missing, key)
                self.assertEqual(item["state"], "incomplete" if key in missing else "verified", key)
                if item["verified"]:
                    self.assertIs(item["statementPreserved"], True, key)
                    self.assertRegex(item["coreSha256"], r"^[a-f0-9]{64}$")
            return reviewed

    def impact(self, index, state, expected, overlays, changed, affected, *, removed=()):
        self.assertIs(self.capabilities["experimental"]["lathProofImpact"], True)
        td = dict(uri=self.uris[index], version=state["version"])
        result = self.call("lath/proofImpact", textDocument=td, revision=state["revision"],
                           snapshot=state["snapshot"])
        self.assertEqual(result["uri"], td["uri"])
        self.assertEqual(result["snapshot"], state["snapshot"])
        self.assertEqual(result["revision"], state["revision"])
        self.assertEqual(result["baseSnapshot"], self.baseline)
        self.assertEqual(result["lockSha256"], revision((self.root / "lath.lock").read_text()))
        self.assertEqual(result["overlays"], sorted(overlays))
        self.assertEqual(result["removed"], sorted(removed))
        verified = all(v["verified"] for v in expected.values())
        self.assertIs(result["verified"], verified)
        self.assertEqual(result["state"], "verified" if verified else "incomplete")
        visible = {name for name, (file, _, _, _, exported, _) in zip(NAMES, DECLARATIONS, strict=True)
                   if name in expected and (file == index or exported)}
        rows = result["claims"]
        self.assertEqual(set(rows), visible)
        self.assertEqual({k for k, row in rows.items() if row["changed"]}, set(changed))
        self.assertEqual({k for k, row in rows.items() if row["affected"]}, set(affected))
        for name, row in rows.items():
            for key in ("state", "verified", "statementPreserved", "coreSha256"):
                self.assertEqual(row[key], expected[name][key], (name, key))
            self.assertEqual(row["paths"], affected.get(name, []), name)
            file = DECLARATIONS[NAMES.index(name)][0]
            self.assertEqual(row["location"]["uri"], self.uris[file])
            self.assertEqual(row["revision"], revision(overlays.get(PATHS[file], self.files[PATHS[file]])))
        self.assertEqual(snapshot(self.root), self.original)
        print("  compared", len(rows), "visible declarations,", len(affected), "affected,",
              len(overlays), "unsaved units,", result["state"], flush=True)
        return rows

    def test_matches_clean_checks(self):
        self.lock()
        seed, draft = self.files[PATHS[0]], self.files[PATHS[2]]
        hole = seed.replace("by inner", "by ?reason")
        longer = draft.replace(" + Scale.Base.value", " + Scale.Base.value + 1")
        first = {PATHS[0]: hole}
        both = {**first, PATHS[2]: longer}
        through = {key: [CHAIN[:i + 1]] for i, key in enumerate(CHAIN)}
        clean = self.clean(self.files)
        with self.session():
            conclusion = self.opened_status(3)
            self.baseline = conclusion["snapshot"]
            self.opened_status(2)
            original = self.opened_status(0)
            start = self.impact(0, original, clean, {}, [], {})
            self.replace(2, 2, longer)
            edited = self.replace(0, 2, hole)
            self.call("lath/proofImpact", -32801, textDocument={"uri": self.uris[3]},
                      snapshot=self.baseline)
            expected = self.clean({**self.files, **both}, CHAIN)
            changed = self.impact(0, edited, expected, both, [FIXED, BOTH],
                                  {**through, BOTH: [[BOTH]]})
            self.assertIn("proof.hole", changed[FIXED]["codes"])
            self.assertIn("proof.incomplete_dependency", changed[CONCLUSION]["codes"])
            for name in ("Scale.Base.value", "Scale.Base.increasing", "Study.Conclusion.reverse"):
                self.assertEqual(start[name], changed[name])
            undo = self.replace(2, 3, draft)
            edited["snapshot"] = undo["snapshot"]
            expected = self.clean({**self.files, **first}, CHAIN)
            self.impact(0, edited, expected, first, [FIXED], through)
            self.close(0)
            self.until_published(self.uris[2])
            restored = self.impact(3, conclusion, clean, {}, [], {})
            for name, claim in restored.items():
                self.assertEqual(start[name], claim)
        self.assertEqual(snapshot(self.root), self.original)

    def test_cancel_and_redact(self):
        self.lock()
        seed = self.files[PATHS[0]]
        edited = seed.replace("hidden : ℕ = 0", "hidden : ℕ = 3")
        overlays = {PATHS[0]: edited}
        with self.session():
            conclusion = self.opened_status(3)
            self.baseline = conclusion["snapshot"]
            self.opened_status(0)
            def request(ident):
                return packet("lath/proofImpact", ident, textDocument={"uri": self.uris[3]})
            self.send(request("cancel"), packet("$/cancelRequest", id="cancel"))
            self.answer("cancel", -32800)
            self.send(request("old"), self.change(0, 2, {"text": edited}))
            self.answer("old", -32801)
            current = self.until_published(self.uris[0])
            self.send(request("old-close"), packet("textDocument/didClose",
                                                   textDocument={"uri": self.uris[0]}))
            # Diagnostics for the closed file and retirement of a request
            # on another file may be delivered in either order.
            retired = [self.receive(), self.receive()]
            [error] = [msg for msg in retired if msg.get("id") == "old-close"]
            self.assertNotIn("result", error)
            self.assertEqual(error["error"]["code"], -32801)
            [closed] = [msg["params"] for msg in retired if msg.get("method") == PUBLISH]
            self.assertEqual((closed["uri"], closed["state"], closed["diagnostics"]),
                             (self.uris[0], "closed", []))
            self.until_published(self.uris[3])
            self.opened_status(0, edited)
            conclusion["snapshot"] = current["snapshot"]
            checked = self.clean({**self.files, **overlays})
            routes = {VALUE: [[None, VALUE]]}
            for name in ("Number.Base.next", "Number.Base.twin", FIXED, BOTH, SELECTED, CONCLUSION):
                routes[name] = [[None, VALUE, name]]
            rows = self.impact(3, conclusion, checked, overlays, [], routes)
            for word in ("Number.Base.hidden", "Number.Base.inner", "Number.Base.step"):
                self.assertNotIn(word, json.dumps(rows))
        self.assertEqual(snapshot(self.root), self.original)
        with self.session(project=False):
            self.assertNotIn("lathProofImpact", self.capabilities.get("experimental", {}))
            self.call("lath/proofImpact", -32601, textDocument={"uri": self.uris[3]})

    def test_changed_route_and_removal(self):
        self.lock()
        # The new route is valid despite the damaged proof in Number.Base.
        seed = self.files[PATHS[0]].replace("by inner", "by ?reason")
        draft = self.files[PATHS[2]].replace("by fixed", "by twin")
        conclusion = self.files[PATHS[3]].split("theorem reverse")[0] + "reference conclusion\n"
        overlays = {PATHS[0]: seed, PATHS[2]: draft, PATHS[3]: conclusion}
        removed = ["Study.Conclusion.reverse"]
        with self.session():
            self.baseline = self.opened_status(3)["snapshot"]
            self.opened_status(0, seed)
            self.opened_status(2, draft)
            current = self.replace(3, 2, conclusion)
            checked = self.clean({**self.files, **overlays}, [FIXED], removed)
            routes = {FIXED: [[FIXED]], SELECTED: [[SELECTED]], CONCLUSION: [[SELECTED, CONCLUSION]]}
            self.impact(3, current, checked, overlays, [FIXED, SELECTED], routes, removed=removed)
        self.assertEqual(snapshot(self.root), self.original)
