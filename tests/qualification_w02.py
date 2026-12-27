"""W02 • Check every simplification prefix and its ordered proof operands."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from lath.backend import ALLOWED, LeanWorker, checked_result
from tests import qualification_explicit as explicit
from tests import qualification_h01 as choices
from tests.formal_scalars import EXAMPLES, PREVIEW, proposition
from tests.qualification_w01 import replay
from tools.spec_mir import export


LATH = EXAMPLES / "Simplification.lath"
LEAN = LATH.with_suffix(".lean")
GOAL = "1 * (0 + x) = (x + 0) * 1"
RESIDUALS = [GOAL, "1 * x = (x + 0) * 1", "x = (x + 0) * 1", "x = x * 1", None]
# Separately certified left and right fragments when the middle is open.
FRAGMENTS = [
    [], ["1 * (0 + x) = 1 * x"], ["1 * (0 + x) = x"],
    ["1 * (0 + x) = x", "x * 1 = (x + 0) * 1"], [],
]
# Discovery order. Each right link is read from its simpler end.
LINKS = [
    ("zero_add", "0 + x = x", "1 * (0 + x)", "1 * x", [1]),
    ("one_mul", "1 * x = x", "1 * x", "x", []),
    ("add_zero", "x + 0 = x", "x * 1", "(x + 0) * 1", [0]),
    ("mul_one", "x * 1 = x", "x", "x * 1", []),
]
CLAIMS = {
    "removeUnits": "∀ (x : ℕ), (x + 0) * 1 = x",
    "unitsOnTheLeft": "∀ (x : ℝ), 1 * (0 + x) = x",
    "balance": "∀ (x : ℕ), " + GOAL,
    "secondSummand": "∀ (x : ℝ), x + x = x + (x + 0) * 1",
}
FACTS = {
    "removeUnits": ["identity1", "identity2"],
    "unitsOnTheLeft": ["inner", "outer"],
    "balance": ["leftSum", "leftProduct", "rightProduct", "rightSum"],
    "secondSummand": ["product", "sum"],
}


def manuscript(domain, goal=GOAL):
    return f"lemma keep\n  let x ∈ {domain}\n  show {goal}\nproof\n  by ?reason\nend\n"


def terms(domain, binder):
    """The exact typed expressions in the four-link example."""
    x = ["reference", domain, binder]
    zero, one = (["number", domain, n] for n in ("0", "1"))
    left = ["+", domain, zero, x]
    right = ["+", domain, x, zero]
    return {
        "x": x, "0 + x": left, "x + 0": right,
        "1 * x": ["*", domain, one, x], "x * 1": ["*", domain, x, one],
        "1 * (0 + x)": ["*", domain, one, left], "(x + 0) * 1": ["*", domain, right, one],
    }


def verified(test, report, signature):
    test.assertIs(report["verified"], True)
    test.assertIs(report["audit"]["audited"], True)
    test.assertEqual(report["diagnostics"], [])
    for phase in ("first", "second"):
        result = report[phase]["result"]
        test.assertEqual(result["status"], "accepted")
        checked_result({k: v for k, v in result.items() if k != "closure"}, ["keep"], [], ALLOWED)
        [proof] = result["declarations"]
        test.assertEqual(proof["type"], signature)
        test.assertNotIn("sorryAx", proof["dependencies"])
    explicit.compare_declaration(test, report["first"]["result"]["declarations"][0], proof)


class Simplification(unittest.TestCase):
    def check_prefix(self, response, domain, budget):
        source = manuscript(domain)
        revision = choices.digest(source)
        self.assertIsNone(response["error"])
        report = response["result"]
        changed = report["source"]
        before, after = report["before"], report["after"]
        self.assertEqual((report["revision"], before["revision"], after["baselineRevision"]),
                         (revision,) * 3)
        self.assertEqual(after["revision"], choices.digest(changed))
        self.assertIs(report["applied"], False)
        self.assertIs(before["verified"], False)
        self.assertIs(after["statementPreserved"], True)
        self.assertIs(after["definitionsPreserved"], True)
        self.assertEqual(after["comparison"]["differences"], [])
        self.assertIs(after["comparison"]["corresponds"], True)
        prefix = f"∀ (x : {domain}), "
        claim = prefix + GOAL
        for side in ("expected", "actual"):
            [row] = after["comparison"][side]["result"]["declarations"]
            self.assertEqual((row["name"], row["type"]), ("keep", f"({claim}) → {claim}"))
        if budget:
            diff = report["diff"]
            self.assertEqual(diff["before"], "by ?reason")
            start, end = diff["span"]
            self.assertEqual(source.encode()[start:end], b"by ?reason")
            self.assertEqual(changed, source.replace("by ?reason", diff["after"]))
        else:
            self.assertEqual(changed, source)
            self.assertIsNone(report["diff"])

        resolution = after["resolution"]
        nodes = {n["id"]: n for n in resolution["mir"]["nodes"]}
        [x] = [key for key, n in nodes.items() if n["kind"] == "binder" and n["name"] == "x"]
        typed = terms(domain, x)

        def equality(text):
            left, right = text.split(" = ")
            return ["=", "Prop", typed[left], typed[right]]

        plan = report["simplification"]
        self.assertEqual((plan["budget"], plan["work"], len(plan["links"])), (budget,) * 3)
        self.assertEqual((plan["goal"], plan["typedGoal"]), (GOAL, equality(GOAL)))
        self.assertEqual(plan["typedGoal"], before["resolution"]["obligations"][0]["goal"])
        order = [i for i in (0, 1, 3, 2) if i < budget]
        self.assertEqual(plan["order"], order)
        for i, link in enumerate(plan["links"]):
            law, fact, left, right, path = LINKS[i]
            self.assertEqual((link["name"], link["law"], link["equality"]),
                             (f"identity{i+1}", law, fact))
            self.assertEqual(link["method"], "additive identity" if i % 2 == 0
                             else "multiplicative identity")
            self.assertEqual((link["side"], link["direction"]),
                             ("left", "forward") if i < 2 else ("right", "reverse"))
            self.assertEqual((link["before"], link["after"], link["path"]), (left, right, path))
            self.assertEqual((link["count"], link["occurrence"]), (1, 1))
            self.assertEqual((link["typedEquality"], link["typedBefore"], link["typedAfter"]),
                             (equality(fact), typed[left], typed[right]))
        obligations = resolution["obligations"]
        sites = [o for o in obligations if "replacement" in o]
        for step, i in zip(sites, order, strict=True):
            site = step["replacement"]
            key = site["equality"]
            self.assertEqual(nodes[key]["name"], f"identity{i+1}")
            self.assertEqual(step["premises"][key], equality(LINKS[i][1]))
            self.assertEqual(site["path"], LINKS[i][4])
            self.assertEqual(step["goal"][2:], [typed[s] for s in LINKS[i][2:4]])

        residual = RESIDUALS[budget]
        self.assertEqual(plan["residual"], residual)
        self.assertEqual(plan["typedResidual"], equality(residual) if residual else None)
        holes = [o["goal"] for o in obligations if o["name"] == "?reason"]
        self.assertEqual(holes, [equality(residual)] if residual else [])
        for part, goal in zip(report["prefixAudits"], FRAGMENTS[budget], strict=True):
            self.assertNotIn("?reason", part["source"])
            self.assertEqual(part["report"]["revision"], choices.digest(part["source"]))
            verified(self, part["report"], prefix + goal)
        self.assertEqual(response["exitCode"], 1 if residual else 0)
        self.assertIs(report["verified"], residual is None)
        self.assertEqual(plan["status"], "exhausted" if residual else "complete")
        if residual:
            self.assertIs(after["verified"], False)
            self.assertEqual([d["code"] for d in report["diagnostics"]], ["proof.hole"])
        else:
            verified(self, after, claim)
        print(" ", domain, budget, order, residual or "checked", flush=True)

    def test_every_prefix(self):
        for domain in ("ℕ", "ℝ"):
            requests = [choices.request("simplify", manuscript(domain), budget=i) for i in range(5)]
            for i, response in enumerate(choices.ProofChoices().service(*requests)):
                with self.subTest(domain=domain, budget=i):
                    self.check_prefix(response, domain, i)

    def check_equality_uses(self, report, source):
        resolution = report["resolution"]
        graph = resolution["mir"]
        self.assertEqual(graph, export(source, unit=report["unit"]))
        nodes = {n["id"]: n for n in graph["nodes"]}
        edges = {(e["from"], e["role"], e["to"]) for e in graph["edges"]}
        sites = [o for o in resolution["obligations"] if "replacement" in o]
        expected = [(claim, name) for claim, names in FACTS.items() for name in names]
        for o, (claim, name) in zip(sites, expected, strict=True):
            self.assertIn(claim, o["step"])
            site = o["replacement"]
            key = site["equality"]
            self.assertEqual(nodes[key]["name"], name)
            self.assertIn(key, o["context"])
            self.assertIn((o["reason"], "uses", site["use"]), edges)
            self.assertIn((site["use"], "refers", key), edges)
            self.assertEqual(site["occurrence"], 2 if claim == "secondSummand" else 1)
            eq = o["premises"][key]
            forward = name not in ("rightProduct", "rightSum", "product", "sum")
            self.assertEqual(site["direction"], "forward" if forward else "reverse")
            self.assertEqual([site["from"], site["to"]], eq[2:] if forward else eq[2:][::-1])

    def test_both_endpoints(self):
        reader = explicit.ExplicitTests()
        lean = replay(LEAN)
        expected = lean["original"]["evidence"]["result"]
        self.assertEqual(expected["status"], "accepted")
        checked_result({k: v for k, v in expected.items() if k != "closure"}, list(CLAIMS), [], ALLOWED)
        self.assertEqual([d["name"] for d in expected["declarations"]], list(CLAIMS))
        for d in expected["declarations"]:
            self.assertEqual(d["type"], CLAIMS[d["name"]])
            self.assertEqual(d["axioms"], sorted(ALLOWED) if "ℝ" in d["type"] else ["propext"])
            print(" ", d["name"], proposition(d), d["type"], flush=True)
        for r, path in ((lean, LEAN), (replay(LATH), LATH)):
            self.assertEqual((r["status"], r["class"], r["verified"]), ("converted", "natural", True))
            self.assertEqual(r["source"], path.read_text(encoding="utf-8"))
            self.assertFalse(r["dependsOnRetainedSource"])
            self.assertEqual(r["fidelity"]["proofStructure"], "checked")
            imported = r["original"] if path == LEAN else r["import"]
            reader.compare_result(expected, imported["evidence"]["result"])
            if path == LATH:
                reader.compare_report(r["original"], expected, r["source"], path.name)
                self.check_equality_uses(r["original"], r["source"])
            reader.compare_report(r["replay"], expected, r["reconstructed"], path.name)
            self.check_equality_uses(r["replay"], r["reconstructed"])
            # A local equality introduced by have is distinct from a
            # hypothesis in the theorem. Inspect each scoped Core operand.
            links = [d for d in r["reading"]["decisions"] if d["candidate"].startswith("substitution")]
            uses = [(claim, name, len(facts) - i - 1) for claim, facts in FACTS.items()
                    for i, name in enumerate(facts)]
            for row, (claim, name, index) in zip(links, uses, strict=True):
                self.assertEqual(row["declaration"], claim)
                self.assertIsNone(row["fallback"])
                self.assertEqual(row["premises"], [])
                [operand] = row["locals"]
                self.assertEqual((operand["sourceName"], operand["index"]), (name, index))
                self.assertTrue(operand["path"].startswith(row["path"] + "."))
            print(" ", path.name, "ten ordered equality uses", flush=True)

    def test_cli_numeric_argument_and_stale_revision(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        path = root / "Main.lath"
        text = "-- α\n" + manuscript("ℝ", "x + (2 + 0) = x + 2").replace("by ?reason", "by ?reason  -- β")
        source = text.replace("\n", "\r\n")
        path.write_bytes(source.encode())

        def run(revision):
            before = choices.snapshot(root)
            proc = subprocess.run([PREVIEW, "simplify", path, "keep", "?reason", "--json", "--budget", "1",
                                   "--revision", revision], cwd=choices.ROOT, capture_output=True, timeout=300)
            self.assertEqual(choices.snapshot(root), before)
            self.assertEqual(proc.stderr, b"")
            data = json.loads(proc.stdout, object_pairs_hook=explicit.unique)
            self.assertEqual(proc.returncode, data["exitCode"])
            return data

        choices.ProofChoices().rejected(run(choices.digest(text)), "edit.conflict")
        response = run(choices.digest(source))
        self.assertEqual(response["exitCode"], 0, response["error"])
        report = response["result"]
        self.assertIs(report["applied"], False)
        self.assertEqual(report["source"], source.replace("by ?reason", report["diff"]["after"]))
        self.assertNotIn("\n", report["source"].replace("\r\n", ""))
        self.assertIn("(2 : ℝ)", report["source"])
        [step] = report["simplification"]["links"]
        self.assertEqual((step["law"], step["path"]), ("add_zero", [1]))
        self.assertEqual(step["typedEquality"][3], ["number", "ℝ", "2"])
        verified(self, report["after"], "∀ (x : ℝ), x + (2 + 0) = x + 2")
        print("  CRLF, comments and typed real numerals preserved", flush=True)

    def test_false_identity(self):
        for domain in ("ℕ", "ℝ"):
            source = manuscript(domain, "x * 0 = x")
            [response] = choices.ProofChoices().service(choices.request("simplify", source, budget=8))
            self.assertEqual(response["exitCode"], 1)
            report = response["result"]
            self.assertFalse(report["verified"])
            self.assertEqual(report["source"], source)
            self.assertIsNone(report["diff"])
            plan = report["simplification"]
            self.assertEqual((plan["status"], plan["work"], plan["links"]), ("stuck", 0, []))
            self.assertEqual(plan["typedGoal"], plan["typedResidual"])
            self.assertEqual(plan["residual"], "x * 0 = x")
        with LeanWorker(timeout=240) as worker:
            for domain in ("ℕ", "ℝ"):
                code = ("import Mathlib.Data.Real.Basic\n"
                        f"theorem invalidUnit (x : {domain}) : x * 0 = x := mul_one x\n")
                result = worker.request("verify", dict(code=code, names=["invalidUnit"]))
                self.assertEqual(result["status"], "rejected")
                self.assertTrue(result["diagnostics"])
                print(" ", domain, "multiplication by zero remains open, mul_one rejected", flush=True)
