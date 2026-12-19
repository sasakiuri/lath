"""Live public input checks. These are untimed and cannot qualify section C."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from benchmarks import public_project
from tests.qualification_modules import BINARY, snapshot, unique
from tests import qualification_service


class ProjectInputTests(unittest.TestCase):
    def invoke(self, cmd, path, *options):
        reply = subprocess.run([BINARY, cmd, path, *options, "--json"],
                               capture_output=True, timeout=900)
        self.assertEqual((reply.returncode, reply.stderr), (0, b""), reply.stdout[:300])
        record = json.loads(reply.stdout, object_pairs_hook=unique)
        self.assertEqual((record["command"], record["exitCode"], record["error"]),
                         (cmd, 0, None))
        return record

    def test_locked_edits(self):
        parent = Path(self.enterContext(TemporaryDirectory()))
        root = parent / "Study"
        public_project.write(root)
        for rel in public_project.LOCK_ORDER:
            build = self.invoke("build", root / rel, "--lock")
            self.assertIs(build["result"]["verified"], False)

        def graph():
            before = snapshot(root)
            result = self.invoke("build", root)["result"]
            self.assertEqual(snapshot(root), before)
            self.assertIs(result["complete"], True)
            self.assertIs(result["verified"], False)
            self.assertEqual(result["proofState"], "unchecked")
            modules = result["modules"]
            self.assertEqual(result["order"], ["Base.M00", "Left.M01", "Right.M02",
                             *(f"Study.M{i:02d}" for i in range(3, 50))])
            self.assertEqual([m["name"] for m in modules], result["order"])
            self.assertEqual([len(m["declarations"]) for m in modules], [20] * 50)
            self.assertEqual(len(result["revisions"]), 51)
            self.assertEqual(result["lockSha256"], build["result"]["lockSha256"])
            print("Linked", result["snapshot"], "50 modules 1000 declarations", flush=True)
            return {d["id"]: d for m in modules for d in m["declarations"]}

        original = graph()
        self.assertEqual(len(original), 1000)
        for kind, ids in (("leaf", [19]), ("dependency", range(10, 20))):
            name, text = public_project.edit(kind, 0)
            target = f"Study.{Path(name).stem}.natural{ids[0]}_0"
            clients = {row["id"] for row in original.values() if target in row["closure"]}
            self.assertEqual({target, *clients}, {f"Study.M{i}.natural{i}_0" for i in ids})
            (root / name).write_bytes(text.encode())
            updated = graph()
            self.assertEqual({k: d["signature"] for k, d in original.items()},
                             {k: d["signature"] for k, d in updated.items()})
            self.assertTrue(original[target]["dependencies"])
            self.assertEqual(updated[target]["dependencies"], [])
            (root / name).write_bytes(public_project.edit(kind, 1)[1].encode())
            self.assertEqual(graph(), original)

    def test_batch_and_proofs(self):
        parent = Path(self.enterContext(TemporaryDirectory()))
        for cmd, text in (("check", public_project.batch()),
                          ("verify", public_project.manuscript(0))):
            source = parent / "Sample.lath"
            source.write_bytes(text.encode())
            before = snapshot(parent)
            record = self.invoke(cmd, source)
            self.assertEqual(snapshot(parent), before)
            self.assertEqual(record["revisions"], {source.name: sha256(text.encode()).hexdigest()})
            result = record["result"]
            self.assertIs(result["verified"], cmd == "verify")
            if cmd == "check":
                self.assertEqual(result["summary"]["compilation"]["count"], 100)
            else:
                qualification_service.ServiceTests().envelope(record)
                self.assertEqual(len(result["lean"]["unapproved"]), 20)
                self.assertTrue(all(v == [] for v in result["lean"]["unapproved"].values()))
            print("Public input", cmd, record["snapshot"], flush=True)
