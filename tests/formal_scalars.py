"""Public FM1 controls shared by the two independently scored scalar proofs."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from lath.backend import ALLOWED, ROOT, LeanWorker, checked_result
from tests.qualification_explicit import check_inventory, compare_declaration, core
from tools.spec_mir import export


EXAMPLES = ROOT / "docs/milestones"
PREVIEW = ROOT / "target/release/lath-preview"
PROBE = ROOT / "target/release/examples/derive_probe"


def command(args, expected=0, *, payload=None):
    p = subprocess.run(args, input=payload, cwd=ROOT, capture_output=True, timeout=300)
    if p.returncode != expected:
        raise AssertionError((str(args), p.returncode, p.stderr[-1000:], p.stdout[:1000]))
    return p.stdout


def proposition(declaration):
    return core(declaration["typeExpr"], declaration["instances"]["typeExpr"])


class ScalarChecks:
    """Use only the two source-controlled examples and their written Lean controls."""

    def setUp(self):
        self.path = EXAMPLES / (self.example + ".lath")
        self.source = self.path.read_text(encoding="utf-8")
        self.reference = self.path.with_suffix(".lean")

    def reference_text(self):
        # The worker accepts a named inventory, without the examples after
        # the namespace. Run the complete file separately, counterexample included.
        namespace, local = self.name.rsplit(".", 1)
        header, rest = self.reference.read_text(encoding="utf-8").split(
            f"namespace {namespace}\n"
        )
        original, controls = rest.split(f"end {namespace}\n")
        self.assertIn("example : ¬", controls)
        self.assertEqual(original.count(f" {local} "), 1)
        return header + original.replace(f" {local} ", f" {self.name} ", 1)

    def independent(self):
        command(["lake", "env", "lean", "-DwarningAsError=true", self.reference])
        with LeanWorker(timeout=240) as worker:
            result = worker.request("verify", {"code": self.reference_text(), "names": [self.name]})
        self.assertEqual(result["status"], "accepted", result["diagnostics"])
        self.assertEqual(result["axioms"], {self.name: sorted(ALLOWED)})
        [declaration] = result["declarations"]
        self.assertEqual(declaration["type"], self.signature)
        return declaration

    def check_roundtrip(self):
        reference = self.independent()
        response = json.loads(command([PREVIEW, "roundtrip", self.path, "--json"]))
        self.assertEqual(response["diagnostics"], [])
        r = response["result"]
        self.assertIs(r["verified"], True)
        self.assertFalse(r["dependsOnRetainedSource"])
        self.assertEqual((r["class"], r["status"]), ("natural", "converted"))
        self.assertEqual(r["fidelity"]["proofStructure"], "checked")
        self.assertNotIn("by Lean ", r["reconstructed"])
        self.assertNotIn("sorry", r["reconstructed"])
        self.assertNotIn("admit", r["reconstructed"])
        decisions = r["reading"]["decisions"]
        self.assertTrue(decisions)
        self.assertTrue(all(d["class"] == "natural" and d["path"] and not d["fallback"]
                            for d in decisions))
        self.assertEqual(r["original"]["revision"], sha256(self.source.encode()).hexdigest())
        self.assertEqual(r["replay"]["revision"], sha256(r["reconstructed"].encode()).hexdigest())
        self.assertEqual(r["original"]["emission"]["names"], [self.name])
        self.assertEqual(r["import"]["status"], "imported")
        self.assertFalse(r["import"]["verified"])
        [imported] = r["import"]["evidence"]["result"]["declarations"]
        for side in ("original", "replay"):
            report = r[side]
            self.assertTrue(report["verified"])
            self.assertEqual(report["diagnostics"], [])
            audit = report["audit"]
            self.assertIs(audit["audited"], True)
            self.assertIs(audit["comparison"]["corresponds"], True)
            self.assertEqual(audit["policy"], dict(foundation=sorted(ALLOWED), additional=[]))
            for stage in ("baseline", "resolved", "first", "second"):
                pair = {"baseline": "original", "resolved": "resolved"}.get(stage)
                exchange = report["baseline"][pair] if pair else report[stage]
                self.assertEqual(exchange["request"]["params"]["closure"], 1)
                result = exchange["result"]
                self.assertEqual(result["status"], "accepted", result["diagnostics"])
                data = {k: v for k, v in result.items() if k != "closure"}
                self.assertIs(checked_result(data, [self.name], [], ALLOWED), data)
                check_inventory(self, result, audit["inventories"][stage])
                [row] = result["declarations"]
                if not pair:
                    compare_declaration(self, imported, row)
                    self.assertEqual(proposition(row), proposition(reference))
                    self.assertEqual(row["axioms"], reference["axioms"])
                    self.assertEqual(row["name"], reference["name"])
                    self.assertEqual(row["kind"], "theorem")
                    self.assertEqual(row["imports"], ["Mathlib.Data.Real.Basic"])
                    self.assertNotIn(self.name, row["dependencies"])
                else:
                    graph = row["typeExpr"]
                    arrow = graph["nodes"][graph["root"]]
                    self.assertEqual(arrow["kind"], "forall")
                    for field in ("domain", "body"):
                        self.assertEqual(core(dict(graph, root=arrow[field]), row["instances"]["typeExpr"]),
                                         proposition(reference))
        result = r["original"]["first"]["result"]
        print(f"{self.name}  {reference['type']}")
        print("  typed statement", proposition(reference))
        print("  direct dependencies", ", ".join(imported["dependencies"]))
        print("  audited declarations", len(result["closure"]), "axioms", imported["axioms"])
        return r, reference, imported

    def check_change(self, old, new):
        self.assertEqual(self.source.count(old), 1)
        with tempfile.TemporaryDirectory() as directory:
            candidate = Path(directory) / self.path.name
            candidate.write_text(self.source.replace(old, new), encoding="utf-8")
            report = json.loads(command([PREVIEW, "verify", candidate, "--against",
                                         self.path, "--json"], 1))
        r = report["result"]
        self.assertEqual(r["lean"]["status"], "accepted")
        self.assertFalse(r["verified"])
        self.assertFalse(r["statementPreserved"])
        self.assertIn(("claim.changed", self.name),
                      [(d["code"], d.get("declaration")) for d in report["diagnostics"]])

    def check_mutations(self, mutations):
        cases = [self.source]
        for old, new, _ in mutations:
            self.assertIn(old, self.source)
            cases.append(self.source.replace(old, new))
        requests = [dict(source=s, unit="Scalar", budget=64) for s in cases]
        positive, *negative = json.loads(command([PROBE, "compile"],
                                                 payload=json.dumps(requests).encode()))
        self.assertEqual(positive["state"], "pending")
        self.assertFalse(positive["verified"])
        graph = positive["resolution"]["mir"]
        self.assertEqual(graph["extensions"], {"realScalars": 1})
        self.assertTrue(export(self.source, unit="Scalar") == graph)
        for (old, new, expected), bad in zip(mutations, negative, strict=True):
            with self.subTest(old=old, new=new):
                self.assertFalse(bad["verified"])
                self.assertEqual(bad["state"], "rejected")
                self.assertIn(expected, [d["code"] for d in bad["diagnostics"]])
                print(f"  {old[:42]!r} → {new[:42]!r}  {expected}")
