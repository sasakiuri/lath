"""Public S03 controls. The oracle uses binding sites, never the term rewriter."""

import random
import unittest

from tools.substitution import alpha_key, substitute

SEED = 0x1A7B2026


def by_site(term, stack=()):
    """Label references by absolute binder depth before any replacement."""
    symbol, typ, *args = term
    if symbol == "reference":
        for depth in range(len(stack) - 1, -1, -1):
            name, domain = stack[depth]
            if name == args[0]:
                if typ != domain:
                    raise AssertionError("Reference type differs from binder domain")
                return "local", typ, depth
        return "external", typ, args[0]
    if symbol in ("∀", "∃"):
        name, domain, body = args
        return symbol, domain, by_site(body, (*stack, (name, domain)))
    if symbol == "number":
        return term
    return (symbol, typ, *(by_site(arg, stack) for arg in args))


def oracle(labelled, mapping):
    # Bound occurrences have already lost their spellings. No substitution
    # on these trees can turn an external into a local or vice versa.
    if labelled[0] == "external":
        return mapping.get(labelled[2], labelled)
    if labelled[0] in {"local", "number"}:
        return labelled
    return (*labelled[:2], *(oracle(x, mapping) for x in labelled[2:]))


def sample(rng, index):
    typ = rng.choice(("ℕ", "ℝ"))
    quantifier = rng.choice(("∀", "∃"))
    relation = rng.choice(("=", "<", "≤"))
    binder = f"bound{index}"
    other = rng.choice(("y", "z", binder + "#0"))
    x, y, z = (("reference", typ, name) for name in ("x", binder, other))
    n = ("number", typ, str(rng.randrange(10000)))
    operator = rng.choice(("+", "*"))
    value = (operator, typ, y, n)
    lhs = (operator, typ, x, z)
    rhs = ("+", typ, y, n)
    if typ == "ℕ" and index % 3 == 0:
        lhs, rhs = ("↑", "ℝ", lhs), ("↑", "ℝ", rhs)
    condition = (relation, "Prop", lhs, rhs)
    # The first occurrence of x is free. The sibling shadows x or the
    # outer quantifier. Some inputs also occupy the first fresh ID.
    nested = rng.choice(("x", binder, other, binder + "#0"))
    sub = (rng.choice(("∀", "∃")), "Prop", nested, typ, condition)
    body = (rng.choice(("∧", "∨", "→", "↔")), "Prop", condition, sub)
    for _ in range(rng.randrange(4)):
        body = ("¬", "Prop", body)
    term = (quantifier, "Prop", binder, typ, body)
    # Replacements are simultaneous. Mapping the bound spelling as well
    # detects both accidental recursive substitution and scope leakage.
    return term, {"x": value, binder: n, other: x}


class SubstitutionTests(unittest.TestCase):
    def test_seeded_substitution(self):
        rng = random.Random(SEED)
        checked = 0
        for index in range(10_000):
            term, mapping = sample(rng, index)
            expected = oracle(by_site(term), {k: by_site(v) for k, v in mapping.items()})
            actual = substitute(term, mapping)
            replay = substitute(term, dict(reversed(list(mapping.items()))))
            if actual != replay or by_site(actual) != expected:
                self.fail(f"seed={SEED} index={index} input={term!r} replacements={mapping!r}")
            # Rebinding the inserted free identity must be observable even
            # when the two variables have the same mathematical type.
            captured = (*actual[:2], term[2], *actual[3:])
            if by_site(captured) == expected or alpha_key(actual) == alpha_key(captured):
                self.fail(f"capture survived seed={SEED} index={index} mutant={captured!r}")
            checked += 1
        self.assertEqual(checked, 10_000)
        x = ("reference", "ℕ", "x")
        y = ("reference", "ℕ", "y")
        self.assertEqual(substitute(("∀", "Prop", "x", "ℕ", ("=", "Prop", x, x)), {"x": y}),
                         ("∀", "Prop", "x", "ℕ", ("=", "Prop", x, x)))
        with self.assertRaisesRegex(ValueError, "requires ℕ"):
            substitute(x, {"x": ("number", "ℝ", "1")})

        def family(name, domain):
            return ("∀", "Prop", name, domain, ("⊥", "Prop"))

        self.assertEqual(alpha_key(family("x", "ℕ")), alpha_key(family("y", "ℕ")))
        self.assertNotEqual(alpha_key(family("x", "ℕ")), alpha_key(family("x", "ℝ")))
