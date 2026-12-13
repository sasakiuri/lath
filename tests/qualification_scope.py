"""Public executable judgment and substitution fixtures for S03."""

import hashlib
import tomllib
import unittest

from tests import substitution_controls
from tools.spec_scope import check
from tools.specification import DIRECTORY


class SubstitutionTests(substitution_controls.SubstitutionTests):
    """Keep the reviewed unittest ID in the qualification module."""


CASES = {r["name"]: r for r in tomllib.loads((DIRECTORY / "judgments.toml").read_text())["case"]}
EXAMPLES = DIRECTORY.parents[1] / "examples"


def codes(report):
    return [issue["code"] for issue in report["diagnostics"]]


class ScopeTests(unittest.TestCase):
    def valid(self, source):
        report = check(source)
        self.assertIs(report["verified"], False)
        self.assertEqual(report["diagnostics"], [])
        self.assertEqual(report["obligations"], [])
        self.assertTrue(report["declarations"])
        self.assertEqual({r["state"] for r in report["declarations"]}, {"pending"})
        return report

    def invalid(self, source, *expected):
        report = check(source)
        self.assertIs(report["verified"], False)
        self.assertEqual(codes(report), list(expected))
        return report

    def test_baseline(self):
        source = CASES["positiveImage"]["source"]
        self.assertEqual(codes(check("-- Comment\n" + source, against=source)), [])
        for rewrite in (
            ("A ⊆ B", "B ⊆ A"), ("A, B", "B, A"), ("f : ℝ → ℝ", "f : ℕ → ℝ"),
            ("x ∈ A →", "x ∈ B →"), ("positiveImage", "other"), ("inside", "alsoInside"),
        ):
            old, new = rewrite
            with self.subTest(old=old):
                result = check(source.replace(old, new), against=source)
                self.assertEqual("claim.changed" in codes(result), old != "inside")
        for left, right in [
            ("define f(x : ℕ) = x", "define f(x : ℕ) = x + 1"),
            ("import A\n", "import B\n"), ("module A\n", "module B\n"),
            ("private ", "public "),
        ]:
            suffix = "" if left.startswith("define") else "define v : ℕ = 0"
            self.assertEqual(codes(check(right + suffix, against=left + suffix)), ["claim.changed"])

    def test_branches(self):
        split = (EXAMPLES / "split_bound.lath").read_text()
        induction = (EXAMPLES / "step_bound.lath").read_text()
        self.valid(split)
        self.valid(induction)
        self.invalid(split.replace("by heq", "by hlt"), "scope.unbound")
        self.invalid(split.replace("by heq", "by hab"), "proof.reason_type_mismatch")
        self.invalid(split.replace("cases hab", "cases hbc"), "proof.cases")
        self.invalid(induction.replace("by monotonicity of the successor", "by ih"),
                     "proof.reason_type_mismatch")
        self.invalid(induction.replace("0 ≤ 0", "k ≤ 0"), "scope.unbound")
        self.invalid(induction.replace("k + 1 ≤", "n + 1 ≤"), "scope.unbound")
        self.invalid(induction.replace("take n", "take n\n  have used : n = n by reflexivity"),
                     "proof.dependent_induction")
        self.invalid(induction.replace("n : ℕ", "n : ℝ"), "proof.induction")
        self.invalid(split.replace("case equality heq", "case equality hab"), "scope.capture")

    def test_definitions(self):
        source = CASES["throughComposition"]["source"]
        result = self.valid(source)
        self.assertEqual(result["declarations"][-1]["dependencies"],
                         ["A", "bump", "embed", "positive"])
        self.invalid("define f(x : ℕ) = y", "scope.unbound")
        self.invalid("define f(x : ℕ) = f(x)", "scope.unbound")
        self.invalid("define f(x : ℕ) = g(x)\ndefine g(x : ℕ) = x", "scope.unbound")
        self.invalid("define f(x : ℕ) : ℝ = x", "type.mismatch")
        self.invalid("define a : ℕ = 0\ndefine a : ℕ = 1", "scope.duplicate")
        self.invalid("define A : Set ℝ = {x | (↑x : ℝ) < 1}", "type.mismatch")
        self.invalid("define f(x : ℕ) : ℝ = x\ndefine y : ℝ = f(1)",
                     "type.mismatch", "proof.rejected_dependency")
        self.valid("define f(x : ℕ) : ℝ = (↑x : ℝ)\ndefine y : ℝ = f(1)")

    def test_dependencies(self):
        prop = "show ∀ n : ℕ, n = n\n"
        base = "axiom original\n" + prop + "end\n"
        users = ("lemma dependent\n" + prop + "proof\nby original\nend\n" +
                 "theorem indirect\n" + prop + "proof\nby dependent\nend\n" +
                 "theorem separate\n" + prop + "proof\ntake n\nby reflexivity\nend\n")
        source = base + users
        self.invalid(source, "axiom.unapproved", "proof.rejected_dependency", "proof.rejected_dependency")
        approval = {(hashlib.sha256(source.encode()).hexdigest(), "original")}
        allowed = check(source, approved_axioms=approval)
        self.assertEqual(codes(allowed), [])
        self.assertIs(allowed["verified"], False)
        self.assertEqual([d["state"] for d in allowed["declarations"]],
                         ["axiom", "conditional_pending", "conditional_pending", "pending"])
        indirect, separate = allowed["declarations"][-2:]
        self.assertEqual(indirect["dependencies"], ["dependent", "original"])
        self.assertEqual(indirect["axioms"], ["original"])
        self.assertEqual(separate["axioms"], [])
        self.assertIn("axiom.unapproved", codes(check(source + "\n", approved_axioms=approval)))
        self.invalid(source.replace("axiom", "conjecture"), "proof.conjecture", "proof.rejected_dependency")
        for reason in ("?gap", "sorry", "admit"):
            draft = "lemma original\n" + prop + "proof\ntake n\nby " + reason + "\nend\n" + users
            result = self.invalid(draft, "proof.hole", "proof.incomplete_dependency",
                                  "proof.incomplete_dependency")
            obligation, = result["obligations"]
            self.assertEqual(obligation["name"], reason)
            self.assertEqual(obligation["goal"][0], "=")
            self.assertEqual(len(obligation["context"]), 1)
            self.assertEqual(result["declarations"][-1]["state"], "pending")

    def test_judgments(self):
        expected = {
            "positiveImage": ["proof.inclusion"],
            "capture": ["scope.capture"],
            "prematureWitness": ["scope.unbound"],
            "localWitness": ["proof.reason_type_mismatch"],
            "branchLeak": ["scope.unbound"],
            "contradiction": ["proof.negation"],
            "conjunction": ["proof.reason_type_mismatch"],
            "union": ["proof.reason_type_mismatch"],
            "throughComposition": ["type.mismatch"],
            "induction": ["proof.reason_type_mismatch"],
            "dependency": ["proof.hole", "proof.incomplete_dependency"],
            "paper": ["document.unresolved"],
        }
        self.assertEqual(expected.keys(), CASES.keys())
        for name, row in CASES.items():
            with self.subTest(rule=name, reason=row["reject"]):
                self.valid(row["source"])
                mutation = row["source"].replace(row["original"], row["mutation"])
                failed = self.invalid(mutation, *expected[name])
                for issue in failed["diagnostics"]:
                    start, end = issue["span"]
                    self.assertTrue(0 <= start < end <= len(mutation.encode()))
                if name == "positiveImage":
                    self.assertIn("claim.changed", codes(check(mutation, against=row["source"])))
                if name == "throughComposition":
                    self.assertEqual(failed["diagnostics"][0]["operation"], "∘")

    def test_quantifiers(self):
        larger = (EXAMPLES / "larger.lath").read_text()
        self.valid(larger)
        self.invalid(larger.replace("choose x + 1", "choose y = x"), "proof.chain_goal")
        direct = CASES["prematureWitness"]["source"]
        self.invalid(direct.replace("choose y = x + 1", "choose y = x"), "proof.adding_one")
        self.invalid(larger.replace("choose x + 1", "choose z = x + 1"), "proof.quantifier")
        self.invalid(larger.replace("choose x + 1", "choose (1 : ℕ)"), "type.mismatch")
        self.invalid("lemma bad\nshow 0 < 1\nproof\nby reflexivity\nend", "type.ambiguous")
        source = ("lemma local\nlet P : ℕ → Prop\nassume found : ∃ n : ℕ, P(n)\n"
                  "show ∃ m : ℕ, P(m)\nproof\nhave again : ∃ i : ℕ, P(i)\nproof\n"
                  "obtain x, localFact from found\nchoose x\nby localFact\nend\nby again\nend")
        self.valid(source)
        self.invalid(source.replace("by again", "choose x\nby localFact"), "scope.unbound")
        self.invalid(source.replace("by again", "by localFact"), "scope.unbound")
