"""Live checks for the persistent Lean backend. Run after building the Lean adapter."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from lath.backend import LeanWorker
from lath.check import revision
from lath.editor import edit
from lath.syntax import parse, render
from lath.verify import roundtrip, verify
from tests.test_check import BOUND, DEPENDENT, LARGER, MISTAKE
from tests.test_syntax import EXAMPLES


class LeanWorkerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worker = cls.enterClassContext(LeanWorker())

    def check_roundtrip(self, source, *, lean):
        report = roundtrip(source, lean=lean, backend=self.worker)
        for field in (
            "statementPreserved",
            "definitionsPreserved",
            "proofPreserved",
            "corePreserved",
            "axiomsPreserved",
            "commentsPreserved",
            "verified",
        ):
            self.assertTrue(report[field], field)
        for endpoint in ("before", "after"):
            self.assertEqual(report[endpoint]["obligations"], [])
            result = report[endpoint]["lean"]
            self.assertEqual(result["status"], "accepted")
            self.assertFalse(any(result["unapproved"].values()))
        return report["before"]["generatedLean"]

    def test_all_fixtures_from_both_languages(self):
        fixtures = sorted(p for p in EXAMPLES.rglob("*") if p.suffix in {".lean", ".lath"})
        self.assertGreaterEqual(len(fixtures), 14)
        for path in fixtures:
            with self.subTest(source=path.relative_to(EXAMPLES)):
                generated = self.check_roundtrip(path.read_text(), lean=path.suffix == ".lean")
                # The semantic examples have no separate Lean input file.
                if path.suffix == ".lath" and not path.with_suffix(".lean").exists():
                    self.check_roundtrip(generated, lean=True)

    def test_mathematical_methods_preserve_the_evidence(self):
        examples = EXAMPLES / "semantic"
        source = (examples / "methods.lath").read_text()
        code = (examples / "methods.lean").read_text()
        self.assertEqual(render(parse(code, lean=True)), source)
        forward = roundtrip(source, backend=self.worker)
        reverse = roundtrip(code, lean=True, backend=self.worker)
        for report in (forward, reverse):
            self.assertTrue(report["verified"])
            self.assertTrue(report["corePreserved"])
            self.assertTrue(report["textPreserved"])
            self.assertEqual(report["before"]["generatedLean"], code)

        steps = forward["before"]["declarations"][0]["steps"]
        expected = [
            ("reflexivity", "rfl", []),
            ("congruence", "congr (congrArg Add.add sameInput) rfl", ["sameInput", "rfl"]),
            ("symmetry", "Eq.symm totalValue", ["totalValue"]),
            ("transitivity", "lt_of_le_of_lt upperBound margin", ["upperBound", "margin"]),
        ]
        for step, (method, term, evidence) in zip(steps, expected, strict=True):
            self.assertEqual(step["method"], method)
            self.assertEqual(step["completion"]["term"], term)
            self.assertEqual(step["completion"]["inferences"][-1]["evidence"], evidence)

        # Unfolding gives x + 1 = x + 1. Commutativity would reverse the summands.
        wrong = source.replace("by reflexivity", "by commutativity of addition")
        failed = verify(wrong, against=source, backend=self.worker)
        self.assertTrue(failed["statementPreserved"])
        self.assertFalse(failed["verified"])
        self.assertEqual(failed["lean"]["status"], "not_run")
        self.assertEqual(failed["diagnostics"][0]["code"], "proof.unresolved")
        self.assertEqual(failed["obligations"][0]["step"], "s1")

    def test_semantic_search_and_budget_are_local_to_the_request(self):
        # Isolate the optional Lean search budget from the local work needed
        # to construct "by adding one" in the Lath source.
        source = BOUND + LARGER
        self.assertFalse(verify(source, budget=0, backend=self.worker)["verified"])
        explicit = render(parse(source), lean=True)

        def search(limit):
            report = verify(
                explicit,
                lean=True,
                search=("strict_bound", "larger"),
                budget=limit,
                backend=self.worker,
            )
            self.assertTrue(report["verified"])
            return report["lean"]["search"]

        first = search(32)
        for item in search(0).values():
            self.assertEqual(item["status"], "budget_exhausted")
            self.assertEqual(item["work"], 0)
            self.assertEqual(item["candidates"], [])
        self.assertEqual(first, search(32))
        order = first["strict_bound"]
        self.assertEqual(order["target"], "a < c")
        self.assertIn({"name": "hab", "type": "a ≤ b"}, order["context"])
        self.assertIn({"name": "hbc", "type": "b < c"}, order["context"])
        for item, lemma in (
            (order, "lt_of_le_of_lt"),
            (first["larger"], "NoMaxOrder.exists_gt"),
        ):
            self.assertEqual(item["status"], "found")
            self.assertLessEqual(item["work"], item["budget"])
            hit = next(c for c in item["candidates"] if c["lemma"] == lemma)
            self.assertTrue(hit["metaChecked"])
            self.assertFalse(hit["verified"])
            self.assertEqual(hit["remaining"], [])
            self.assertTrue(hit["term"])

    def test_duplicate_search_targets_share_one_budget(self):
        report = verify(
            BOUND, search=("strict_bound", "strict_bound"), budget=1, backend=self.worker
        )
        self.assertTrue(report["verified"])
        results = report["lean"]["search"]
        self.assertEqual(list(results), ["strict_bound"])
        self.assertEqual(results["strict_bound"]["work"], 1)

    def test_kernel_evidence(self):
        report = verify(DEPENDENT, expand="strict_bound", backend=self.worker)
        self.assertTrue(report["verified"])
        lean = report["lean"]
        self.assertEqual(set(lean["axioms"]), {"helper", "strict_bound"})
        self.assertIn("propext", lean["axioms"]["strict_bound"])
        self.assertIn("@Trans.trans", lean["expanded"])
        theorem = lean["declarations"][1]
        self.assertIn("helper", theorem["dependencies"])
        for field, kind in (("typeExpr", "forall"), ("bodyExpr", "lambda")):
            graph = theorem[field]
            self.assertEqual(graph["nodes"][graph["root"]]["kind"], kind)
            self.assertIn("bvar", {node["kind"] for node in graph["nodes"]})

    def test_different_valid_statements_do_not_solve_the_original(self):
        stronger = MISTAKE.replace("hab : a ≤ b", "hab : a < b")
        changed_goal = BOUND.replace("show a < c", "show a ≤ b").replace("      < c  by hbc\n", "")
        for altered in (stronger, changed_goal):
            with self.subTest(altered=altered):
                report = verify(altered, against=BOUND, backend=self.worker)
                self.assertEqual(report["lean"]["status"], "accepted")
                self.assertFalse(report["statementPreserved"])
                self.assertEqual(report["diagnostics"][-1]["code"], "claim.changed")
                self.assertFalse(report["verified"])

    def test_different_definition_bodies_are_detected(self):
        original = "define bump(x : ℝ) = x + 1"
        before = verify(original, backend=self.worker)
        after = verify("define bump(x : ℝ) = x", against=original, backend=self.worker)
        self.assertTrue(before["verified"])
        self.assertEqual(after["lean"]["status"], "accepted")
        left, right = (r["lean"]["declarations"][0] for r in (before, after))
        self.assertEqual(left["typeExpr"], right["typeExpr"])
        self.assertNotEqual(left["bodyExpr"], right["bodyExpr"])
        self.assertFalse(after["definitionsPreserved"])
        self.assertFalse(after["verified"])

    def test_rejections_and_recovery(self):
        source = (EXAMPLES / "strict_bound.lean").read_text()

        def submit(code):
            # Bypass the local proof checker to exercise actual backend rejection.
            return self.worker.request("verify", {"code": code, "names": ["strict_bound"]})

        wrong = submit(source.replace(":= hab", ":= hbc"))
        self.assertEqual(wrong["status"], "rejected")
        error = next(d for d in wrong["diagnostics"] if d["severity"] == "error")
        self.assertEqual(error["line"], 5)
        self.assertGreater(error["column"], 0)
        for bad in (
            source.replace("Mathlib.Data.Real.Basic", "Lean"),
            source.replace("theorem strict_bound", "axiom extra : False\ntheorem strict_bound"),
            source.replace(":= hab", ":= by sorry"),
            source.replace(":= hbc", ":= by admit"),
            source + "example : False := by sorry\n",
        ):
            with self.subTest(source=bad):
                result = submit(bad)
                self.assertEqual(result["status"], "rejected")
                self.assertTrue(result["diagnostics"])
        self.assertEqual(submit(source)["status"], "accepted")

    def test_only_used_nested_proofs_are_permitted(self):
        report = verify("define twiceReal(x : ℝ) = 2 * x", backend=self.worker)
        self.assertTrue(report["verified"])
        self.assertEqual(report["lean"]["auxiliaries"], ["twiceReal._proof_1"])
        extra = report["generatedLean"] + "theorem twiceReal._proof_2 : True := True.intro\n"
        raw = self.worker.request("verify", {"code": extra, "names": ["twiceReal"]})
        self.assertEqual(raw["status"], "audit_failed")

    def test_no_declaration_survives_between_requests(self):
        def submit(name, proof):
            code = f"import Mathlib.Data.Real.Basic\ntheorem {name} : True := {proof}\n"
            return self.worker.request("verify", {"code": code, "names": [name]})

        self.assertEqual(submit("localFact", "True.intro")["status"], "accepted")
        self.assertEqual(submit("otherFact", "localFact")["status"], "rejected")
        self.assertEqual(submit("localFact", "True.intro")["status"], "accepted")

    def test_draft_audits_one_automatic_step_before_closing_the_proof(self):
        source = BOUND.replace("by hab", "by ?first").replace("by hbc", "by ?last")
        with TemporaryDirectory() as folder:
            path = Path(folder) / "draft.lath"
            path.write_text(source)
            first = edit(
                path,
                "strict_bound",
                "?first",
                "a ≤ b  by auto",
                expected=revision(source),
                apply=True,
                draft=True,
                backend=self.worker,
            )
            self.assertTrue(first["applied"])
            self.assertTrue(first["stepAudit"]["verified"])
            self.assertFalse(first["verified"])
            self.assertEqual(path.read_text(), source.replace("?first", "auto"))
            last = edit(
                path,
                "strict_bound",
                "?last",
                "< c  by auto",
                expected=first["after"]["revision"],
                apply=True,
                backend=self.worker,
            )
            self.assertTrue(last["applied"])
            self.assertTrue(last["verified"])
            self.assertIn("@Trans.trans", last["after"]["lean"]["expansions"]["strict_bound"])
