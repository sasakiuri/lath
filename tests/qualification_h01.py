"""H01 • Choose proof evidence by identity and check the resulting Lean term."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tests.qualification_modules import BINARY, snapshot, unique


ROOT = Path(__file__).resolve().parents[1]
KEEP = """lemma keep
  let P : Prop
  assume h : P
  assume k : P
  show P
proof
  by ?reason
end
"""
BRANCHES = """lemma keep
  let P : Prop
  assume both : P ∨ P
  show P
proof
  cases both
  case left h
    by ?first
  case right k
    by ?second
end
"""
PRODUCT = """lemma keep
  let x, u, v ∈ ℝ
  assume hu : 0 < u
  assume hv : 0 < v
  show x < x + u * v
proof
  since 0 < u * v
    x < x + u * v
  therefore x < x + u * v
end
"""
CHAIN = """lemma keep
let a,b,c : ℝ
assume h : a ≤ b
assume k : b < c
show a < c
proof
by ?reason
end
"""


def request(method, source=KEEP, step="?reason", **options):
    params = dict(unit="Main.lath", source=source, step=step, declaration="keep")
    return dict(version=2, method=method, params={**params, **options})


def digest(text):
    return sha256(text.encode()).hexdigest()


class ProofChoices(unittest.TestCase):
    def service(self, *requests):
        lines = [json.dumps(dict(r, id=i)) + "\n" for i, r in enumerate(requests)]
        process = subprocess.run([BINARY, "serve", "--protocol", "2"], cwd=ROOT,
                                 input="".join(lines).encode(), capture_output=True, timeout=600)
        self.assertEqual((process.returncode, process.stderr), (0, b""))
        replies = [json.loads(s, object_pairs_hook=unique) for s in process.stdout.splitlines()]
        self.assertEqual([r["id"] for r in replies], list(range(len(requests))))
        for r, req in zip(replies, requests, strict=True):
            self.assertEqual((r["version"], r["command"]), (2, req["method"]))
            if r["revisions"] is not None:
                params = req["params"]
                self.assertEqual(r["revisions"], {params["unit"]: digest(params["source"])})
        return replies

    def menu(self, source=KEEP, step="?reason"):
        [response] = self.service(request("search", source, step))
        self.assertEqual(response["exitCode"], 0, response.get("error"))
        result = response["result"]
        self.assertIs(result["verified"], False)
        rows = result["candidates"]
        self.assertTrue(rows)
        self.assertEqual(rows, result["completion"]["candidates"])
        self.assertEqual(len({c["candidateId"] for c in rows}), len(rows))
        for row in rows:
            self.assertIs(row["verified"], False)
            self.assertRegex(row["candidateId"], r"^[0-9a-f]{64}$")
            self.assertEqual(row["complete"], not row["missing"] and not row["remaining"])
            for pos in row["premiseSources"]:
                fact = pos["premise"]
                if fact["id"] != result["stepId"]:
                    self.assertEqual(fact["type"], result["premises"][fact["id"]])
                    lo, hi = fact["span"]
                    self.assertEqual(source.encode()[lo:hi].decode(), fact["name"])
        return rows

    def rejected(self, response, code):
        self.assertEqual(response["exitCode"], 2, response.get("error"))
        self.assertIsNone(response["result"])
        self.assertEqual(response["error"]["code"], code)

    def checked(self, reply, row, replacement, source=KEEP):
        self.assertEqual(reply["exitCode"], 0, reply["error"])
        result = reply["result"]
        proposed = source.replace("?reason", replacement)
        self.assertEqual(result["candidate"], row)
        self.assertIs(result["candidate"]["verified"], False)
        self.assertIs(result["verified"], True)
        self.assertIs(result["applied"], False)
        self.assertEqual(result["source"], proposed)
        start = source.encode().index(b"?reason")
        self.assertEqual(result["diff"], dict(span=[start, start + 7], before="?reason",
                                               after=replacement, **{"class": "review"}))
        self.assertEqual(result["revision"], digest(source))
        after = result["after"]
        self.assertEqual(after["revision"], digest(proposed))
        self.assertIs(after["statementPreserved"], True)
        self.assertIs(after["audit"]["audited"], True)
        [entry] = after["completion"]["entries"]
        self.assertEqual(entry["term"], "«" + row["name"] + "»")
        self.assertEqual(entry["status"], "checked")

        # Read the kernel expressions directly. With P, h and k introduced
        # in order, a reference to h is bound index 1 and k is index 0.
        expected = {"h": 1, "k": 0}[row["name"]]
        for phase in ("first", "second"):
            body = after[phase]["result"]
            self.assertEqual(body["status"], "accepted")
            [theorem] = body["declarations"]
            self.assertEqual(theorem["axioms"], [])
            graph = theorem["bodyExpr"]
            nodes = graph["nodes"]
            node = nodes[graph["root"]]
            for name in ("P", "h", "k"):
                self.assertEqual((node["kind"], node["name"]), ("lambda", name))
                node = nodes[node["body"]]
            self.assertEqual(node, {"kind": "bvar", "index": expected})
        print(" ", row["name"], row["id"], "checked twice at bound index", expected, flush=True)

    def test_both_kernel_operands_and_default(self):
        h, k = self.menu()
        self.assertEqual([h["name"], k["name"]], ["h", "k"])
        self.assertEqual(h["type"], k["type"])
        self.assertNotEqual(h["id"], k["id"])
        for row in (h, k):
            [where] = row["premiseSources"]
            self.assertEqual(where["role"], "head")
            self.assertEqual(where["premise"]["id"], row["id"])
        default, left, right = self.service(request("prove"),
            request("prove", candidateId=h["candidateId"]),
            request("prove", candidateId=k["candidateId"], revision=digest(KEEP)))
        self.checked(default, h, "Lean h")
        self.checked(left, h, "h")
        self.checked(right, k, "k")

    def test_branch_and_snapshot_identity(self):
        [left] = self.menu(BRANCHES, "?first")
        [right] = self.menu(BRANCHES, "?second")
        self.assertEqual([left["name"], right["name"]], ["h", "k"])
        _, k = self.menu()
        stale = KEEP.replace("  assume k : P\n", "")
        bad = (
            request("prove", BRANCHES, "?first", candidateId=right["candidateId"]),
            request("prove", BRANCHES, "?second", candidateId=left["candidateId"]),
            request("prove", stale, candidateId=k["candidateId"]),
            request("prove", KEEP + "\n", candidateId=k["candidateId"]),
            request("prove", candidateId=k["candidateId"], unit="Other.lath"),
            request("prove", candidateId=k["candidateId"], budget=17),
            request("prove", candidateId="0" * 64),
        )
        for reply in self.service(*bad):
            self.rejected(reply, "proof.unknown_candidate")
        [conflict] = self.service(request("prove", stale, candidateId=k["candidateId"],
                                          revision=digest(KEEP)))
        self.rejected(conflict, "edit.conflict")

    def test_cli_and_unwritten_rejections(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        path = root / "Main.lath"
        source = ("-- α\n" + KEEP).replace("\n", "\r\n")
        path.write_bytes(source.encode())

        def run(method, *options):
            before = snapshot(root)
            proc = subprocess.run([BINARY, method, path, "keep", "?reason", "--json", *options],
                                  cwd=ROOT, capture_output=True, timeout=300)
            self.assertEqual(snapshot(root), before)
            data = json.loads(proc.stdout, object_pairs_hook=unique)
            self.assertEqual(proc.returncode, data["exitCode"])
            self.assertEqual(proc.stderr, b"")
            return data

        h, k = run("search")["result"]["candidates"]
        self.assertEqual(h["name"], "h")
        choice = k["candidateId"]
        good = run("prove", "--candidate", choice, "--revision", digest(source))
        self.checked(good, k, "k", source)
        self.rejected(run("prove", "--candidate", "f" * 64), "proof.unknown_candidate")
        path.write_bytes(source.replace("  assume k : P\r\n", "").encode())
        self.rejected(run("prove", "--candidate", choice), "proof.unknown_candidate")
        self.rejected(run("prove", "--candidate", choice, "--revision", digest(source)),
                      "edit.conflict")

    def test_incomplete_choices_and_product_sign(self):
        complete, partial = self.menu(CHAIN)
        self.assertTrue(complete["complete"])
        self.assertEqual(partial["remaining"], ["a < b"])
        self.assertEqual(partial["premiseSources"][0]["index"], 1)
        [reply] = self.service(request("prove", CHAIN, candidateId=partial["candidateId"]))
        self.rejected(reply, "proof.incomplete_candidate")
        [product] = self.menu(PRODUCT, "s1")
        self.assertEqual([x["premise"]["name"] for x in product["premiseSources"]],
                         ["mul_pos", "hu", "hv"])
        missing = PRODUCT.replace("  assume hv : 0 < v\n", "")
        [unfinished] = self.menu(missing, "s1")
        self.assertEqual(unfinished["remaining"], ["0 < v"])
        self.assertEqual(unfinished["premiseSources"][0]["premise"]["name"], "hu")
        invalid, unchosen = self.service(request("prove", missing, "s1",
                                                  candidateId=unfinished["candidateId"]),
                                         request("prove", missing, "s1"))
        self.rejected(invalid, "proof.incomplete_candidate")
        self.assertEqual(unchosen["exitCode"], 1)
        self.assertIsNone(unchosen["result"]["replacement"])
        self.assertIs(unchosen["result"]["verified"], False)
        self.assertIs(unchosen["result"]["applied"], False)

    def test_no_proof_payload_or_rank(self):
        replies = self.service(request("prove", candidateId=2), request("prove", candidateId="k"),
                               request("prove", candidateId=None), request("prove", candidate={"rank": 2}),
                               request("prove", candidateId="a"*64, replacement="k"),
                               request("search", candidateId="a"*64))
        for reply in replies:
            self.rejected(reply, "invalid_params")
