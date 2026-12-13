"""Public v1 catalog controls. Use --lean for the pinned elaboration checks."""

import subprocess
import sys
import unittest
from itertools import product
from pathlib import Path

from lath.check import analyze
from lath.syntax import parse, render
from lath.vocabulary import METHODS as REFERENCE_METHODS
from tests.test_vocabulary import BOUND, INDUCTION, SPLIT
from tools.spec_catalog import (
    ALIASES, METHODS, SIGNATURES, Method, method_source, numeral_type, operation,
)


def lean_example(case: Method) -> str:
    """Fully explicit reference example, independent of the Lath printer."""
    facts = "".join(f" (h{i} : {p})" for i, p in enumerate(case.premises))
    return (
        f"theorem result (x y z w : {case.domain}){facts} : {case.goal} := by\n"
        f"  calc\n    {case.goal} := {case.proof}\n"
    )


class CatalogTests(unittest.TestCase):
    def test_closed_signatures(self):
        seen = set()

        def check(result, symbol, *args):
            self.assertEqual(operation(symbol, *args), result)
            seen.add((symbol, *args))
            with self.assertRaises(ValueError):
                operation(symbol, *args, "ℕ")
            if args:
                with self.assertRaises(ValueError):
                    operation(symbol, *args[:-1])

        check("Prop", "⊥")
        check("Prop", "¬", "Prop")
        check("ℝ", "↑", "ℕ")
        for op in ("→", "↔", "∧", "∨"):
            check("Prop", op, "Prop", "Prop")
        for t, other in (("ℕ", "ℝ"), ("ℝ", "ℕ")):
            sets = f"Set {t}"
            check("Prop", "∀", t, "Prop")
            check("Prop", "∃", t, "Prop")
            check("Prop", "∈", t, sets)
            check("Prop", "apply", f"{t} → Prop", t)
            check(t, "^ 2", t)
            for op in ("+", "*", "<", "≤", "="):
                check(t if op in ("+", "*") else "Prop", op, t, t)
                with self.assertRaises(ValueError):
                    operation(op, t, other)
            for op in ("⊆", "∩", "∪", "="):
                check(sets if op in ("∩", "∪") else "Prop", op, sets, sets)
                with self.assertRaises(ValueError):
                    operation(op, sets, f"Set {other}")
            for u in ("ℕ", "ℝ"):
                f = f"{t} → {u}"
                check(u, "apply", f, t)
                check("Prop", "=", f, f)
                with self.assertRaises(ValueError):
                    operation("apply", f, other)
                for v in ("ℕ", "ℝ"):
                    check(f"{v} → {u}", "∘", f, f"{v} → {t}")
                    with self.assertRaises(ValueError):
                        operation("∘", f, f"{v} → {other}")
        self.assertEqual(set(SIGNATURES), seen)
        self.assertEqual(len(seen), 51)

    def test_numerals_need_one_unambiguous_type(self):
        self.assertEqual(numeral_type("ℝ", "ℝ"), "ℝ")
        self.assertEqual(numeral_type(scalar_binders=("ℕ", "ℕ")), "ℕ")
        self.assertEqual(numeral_type("ℕ", scalar_binders=("ℕ", "ℝ")), "ℕ")
        for constraints in [(), ("ℕ", "ℝ"), ("Set ℝ",)]:
            with self.subTest(constraints=constraints), self.assertRaises(ValueError):
                numeral_type(*constraints)
            with self.assertRaises(ValueError):
                numeral_type(scalar_binders=constraints)

    def test_no_implicit_cast_reverse_cast_or_type_collapse(self):
        for key in [
            ("↑", "ℝ"), ("↑", "Set ℕ"), ("↑", "ℕ → ℝ"), ("+", "?", "?"),
            ("∈", "ℕ", "Set ℝ"), ("∈", "ℕ", "ℕ"), ("apply", "Set ℕ", "ℕ"),
            ("=", "ℕ → ℝ", "ℝ → ℕ"), ("=", "ℕ → Prop", "ℕ → Prop"),
            ("=", "Set ℝ", "ℝ → Prop"), ("=", "Prop", "Prop"),
            ("→", "Prop", "ℝ"), ("∀", "Set ℕ", "Prop"), ("∃", "ℝ", "ℝ"),
            ("∪", "ℕ", "ℕ"), ("^ 3", "ℕ"), ("+", "ℤ", "ℤ"),
        ]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                operation(*key)

    def test_each_phrase_selects_the_expected_evidence_in_both_directions(self):
        self.assertEqual(len(METHODS), 42)
        self.assertEqual(set(METHODS), set(REFERENCE_METHODS))
        for phrase, case in METHODS.items():
            with self.subTest(phrase=phrase):
                self.assertNotEqual(bool(case.premises), bool(case.wrong_goal))
                source = method_source(phrase)
                expected = "import Mathlib.Data.Real.Basic\n\n" + lean_example(case)
                self.assertEqual(analyze(parse(source), source)["diagnostics"], [])
                self.assertEqual(render(parse(source), lean=True), expected)
                natural = render(parse(expected, lean=True))
                self.assertEqual(render(parse(natural), lean=True), expected)
                bad = method_source(phrase, reject=True)
                failure = analyze(parse(bad), bad)["diagnostics"][0]
                self.assertEqual(failure["code"], "proof.unresolved")
                self.assertIn(phrase, failure["message"])

    def test_legacy_spelling_preserves_the_rule_and_its_failure(self):
        times = method_source("multiplicative identity")
        fixtures = {
            "calc": (BOUND, "a ≤ b  by", "a < b  by", "proof.reason_type_mismatch"),
            "case lt": (SPLIT, "by smaller", "by equal", "proof.unknown_reason"),
            "case eq": (SPLIT, "by equal", "by smaller", "proof.unknown_reason"),
            "case succ": (INDUCTION, "1 + 1  by automatic reasoning", "1 + 1  by previous",
                          "proof.reason_type_mismatch"),
            "by auto": (BOUND, "second : b < c", "second : b ≤ c", "proof.unresolved"),
            "<=": (BOUND, "first : a ≤ b", "first : b ≤ a", "proof.reason_type_mismatch"),
            "×": (times, "1 = x", "0 = x", "proof.unresolved"),
            "·": (times, "1 = x", "0 = x", "proof.unresolved"),
        }
        self.assertEqual(fixtures.keys(), ALIASES.keys())
        for alias, (source, before, after, reason) in fixtures.items():
            with self.subTest(alias=alias):
                canonical = ALIASES[alias]
                old = source.replace(canonical, alias)
                self.assertNotEqual(old, source)
                self.assertEqual(parse(old), parse(source))
                lean = render(parse(source), lean=True)
                self.assertEqual(render(parse(old), lean=True), lean)
                self.assertEqual(render(parse(render(parse(lean, lean=True))), lean=True), lean)
                bad = source.replace(before, after)
                for variant in (bad, bad.replace(canonical, alias)):
                    self.assertEqual(analyze(parse(variant), variant)["diagnostics"][0]["code"], reason)

    def test_legacy_raw_proofs_require_exact_evidence(self):
        for name in ("reflexivity", "symmetry"):
            case = METHODS[name]
            expected = "import Mathlib.Data.Real.Basic\n\n" + lean_example(case)
            for marker in ("by ", "by Lean "):
                with self.subTest(phrase=name, marker=marker):
                    reason = marker + case.proof
                    source = method_source(name).replace("by " + name, reason)
                    bad = method_source(name, reject=True).replace("by " + name, reason)
                    self.assertEqual(render(parse(source), lean=True), expected)
                    self.assertIn("by " + name, render(parse(expected, lean=True)))
                    self.assertEqual(analyze(parse(bad), bad)["diagnostics"][0]["code"],
                                     "proof.unknown_reason")


def structure_guards():
    """Syntactic checks of the selected instances under the locked import."""
    yield "(fun n : ℕ => (↑n : ℝ)) =ₛ (fun n : ℕ => @Nat.cast Real Real.instNatCast n)"
    yield "(0 : ℝ) =ₛ @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)"
    yield "(1 : ℝ) =ₛ @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)"
    yield (
        "(3 : ℝ) =ₛ @OfNat.ofNat Real (nat_lit 3) "
        "(@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@instNatAtLeastTwo 1))"
    )
    yield "(3 : ℕ) =ₛ @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))"
    yield "(fun p : Prop => ¬ p) =ₛ (fun p : Prop => Not p)"
    yield "(fun p q : Prop => p → q) =ₛ (fun p q : Prop => ∀ _ : p, q)"
    for op, head in [("∧", "And"), ("∨", "Or"), ("↔", "Iff")]:
        yield f"(fun p q : Prop => p {op} q) =ₛ (fun p q : Prop => {head} p q)"
    for t in ("Nat", "Real"):
        def instance(name):
            return f"inst{name}Nat" if t == "Nat" else f"Real.inst{name}"

        for op, head in [("+", "Add"), ("*", "Mul")]:
            yield (
                f"(fun x y : {t} => x {op} y) =ₛ (fun x y : {t} => "
                f"@H{head}.h{head} {t} {t} {t} (@instH{head} {t} {instance(head)}) x y)"
            )
        for op, head in [("<", "LT"), ("≤", "LE")]:
            yield (
                f"(fun x y : {t} => x {op} y) =ₛ (fun x y : {t} => "
                f"@{head}.{head.lower()} {t} {instance(head)} x y)"
            )
        yield (
            f"(fun x : {t} => x ^ 2) =ₛ (fun x : {t} => @HPow.hPow {t} Nat {t} "
            f"(@instHPow {t} Nat (@Monoid.toNatPow {t} {t}.instMonoid)) x "
            "(@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))"
        )
        yield (
            f"(fun (x : {t}) (A : Set {t}) => x ∈ A) =ₛ (fun (x : {t}) (A : Set {t}) => "
            f"@Membership.mem {t} (Set {t}) (@Set.instMembership {t}) A x)"
        )
        yield (
            f"(fun P : {t} → Prop => {{x : {t} | P x}}) =ₛ "
            f"(fun P : {t} → Prop => @setOf {t} (fun x : {t} => P x))"
        )
        for op, head, name in [
            ("⊆", "HasSubset.Subset", "HasSubset"),
            ("∩", "Inter.inter", "Inter"),
            ("∪", "Union.union", "Union"),
        ]:
            yield (
                f"(fun A B : Set {t} => A {op} B) =ₛ (fun A B : Set {t} => "
                f"@{head} (Set {t}) (@Set.inst{name} {t}) A B)"
            )
        for typ in [t, f"Set {t}", f"{t} → Nat", f"{t} → Real"]:
            yield f"(fun x y : {typ} => x = y) =ₛ (fun x y : {typ} => @Eq ({typ}) x y)"
        yield f"(fun P : {t} → Prop => ∃ x, P x) =ₛ (fun P : {t} → Prop => @Exists {t} (fun x => P x))"
    for t, u, v in product(("Nat", "Real"), repeat=3):
        args = f"(f : {u} → {v}) (g : {t} → {u})"
        yield f"(fun {args} => f ∘ g) =ₛ (fun {args} => @Function.comp {t} {u} {v} f g)"


def replay():
    commands = ["import Mathlib.Data.Real.Basic"]
    guards = list(structure_guards())
    commands.extend("#guard_expr " + g for g in guards)
    commands.extend(lean_example(case).replace("theorem result", "example") for case in METHODS.values())
    subprocess.run(
        ["lake", "env", "lean", "-DautoImplicit=false", "-Dlinter.unusedVariables=false", "--stdin"],
        cwd=Path(__file__).resolve().parents[1], input="\n".join(commands), text=True,
        check=True, timeout=90,
    )
    print(f"Lean accepted {len(guards)} expression checks and {len(METHODS)} method examples.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        replay()
    else:
        unittest.main()
