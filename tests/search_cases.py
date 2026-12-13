"""Public theorem retrieval queries and their hand-written application expectations."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Application:
    name: str
    arguments: dict
    requires: tuple = ()


@dataclass(frozen=True)
class Case:
    domain: str
    goal: str
    applications: tuple
    facts: tuple = ()

    def source(self):
        facts = "".join(f"  assume h{i} : {p}\n" for i, p in enumerate(self.facts))
        return (
            f"theorem query\n  let x, y, z, w ∈ {self.domain}\n"
            f"  let A, B, C : Set {self.domain}\n{facts}"
            f"  show {self.goal}\nproof\n  by ?goal\nend\n"
        )


def equality(domain, goal, *specific, facts=()):
    """Include both general ways to attack an equality, even without evidence."""
    a, b = goal.split(" = ")
    return Case(domain, goal, (
        *specific,
        Application("Eq.symm", dict(a=b, b=a), (f"{b} = {a}",)),
        Application("le_antisymm", dict(a=a, b=b), (f"{a} ≤ {b}", f"{b} ≤ {a}")),
    ), facts)


def weak(domain, goal, *specific, facts=()):
    a, b = goal.split(" ≤ ")
    return Case(domain, goal, (
        *specific,
        Application("le_of_lt", dict(a=a, b=b), (f"{a} < {b}",)),
    ), facts)


def goals():
    # Every two-domain law is exercised at both signatures. Compound
    # arguments check exact trees rather than just variable spelling.
    for domain in ("ℕ", "ℝ"):
        yield equality(domain, "x = x", Application("Eq.refl", dict(a="x")))
        yield equality(domain, "x + y = y + x", Application("add_comm", dict(a="x", b="y")))
        yield equality(domain, "(x + 1) * z = z * (x + 1)",
                       Application("mul_comm", dict(a="x + 1", b="z")))
        yield equality(domain, "x + y + z = x + (y + z)",
                       Application("add_assoc", dict(a="x", b="y", c="z")))
        yield equality(domain, "x * y * z = x * (y * z)",
                       Application("mul_assoc", dict(a="x", b="y", c="z")))
        yield equality(domain, "x * y + 0 = x * y", Application("add_zero", dict(a="x * y")))
        yield equality(domain, "0 + x = x", Application("zero_add", dict(a="x")))
        yield equality(domain, "1 * z = z", Application("one_mul", dict(a="z")))
        yield equality(domain, "(y + w) * 1 = y + w", Application("mul_one", dict(a="y + w")))

    yield equality("ℝ", "x = y", facts=("y = x",))
    yield equality("ℕ", "x = z", Application(
        "Eq.trans", dict(a="x", b="y", c="z"), ("x = y", "y = z"),
    ), facts=("x = y", "y = z"))
    yield equality("ℝ", "x = w", facts=("x ≤ w", "w ≤ x"))
    yield equality("ℝ", "x + 1 = z", Application(
        "Eq.trans", dict(a="x + 1", b="y", c="z"), ("x + 1 = y", "y = z"),
    ), facts=("y = z",))

    for domain in ("ℕ", "ℝ"):
        yield weak(domain, "x ≤ x", Application("le_refl", dict(a="x")))
        yield weak(domain, "x ≤ y", facts=("x < y", "x < y") if domain == "ℝ" else ())
        yield weak(domain, "x ≤ z", Application(
            "le_trans", dict(a="x", b="y", c="z"), ("x ≤ y", "y ≤ z"),
        ), facts=("x ≤ y", "y ≤ z") if domain == "ℝ" else ("x ≤ y",))
        yield Case(domain, "x < z", (Application(
            "lt_trans", dict(a="x", b="y", c="z"), ("x < y", "y < z"),
        ),), ("x < y", "y < z") if domain == "ℕ" else ("y < z",))
        yield weak(domain, "x + z ≤ y + w", Application(
            "add_le_add", dict(a="x", b="y", c="z", d="w"), ("x ≤ y", "z ≤ w"),
        ), facts=("x ≤ y", "z ≤ w") if domain == "ℕ" else ("z ≤ w",))

    product = Application("mul_nonneg", dict(a="x", b="y"), ("0 ≤ x", "0 ≤ y"))
    yield weak("ℝ", "0 ≤ x * y", product,
               Application("le_trans", dict(a="0", b="x", c="x * y"), ("0 ≤ x", "x ≤ x * y")),
               Application("le_trans", dict(a="0", b="y", c="x * y"), ("0 ≤ y", "y ≤ x * y")),
               facts=("0 ≤ x", "0 ≤ y"))
    yield weak("ℕ", "0 ≤ x * y", product, Application("Nat.zero_le", dict(a="x * y")))
    yield weak("ℕ", "0 ≤ x", Application("Nat.zero_le", dict(a="x")))
    yield weak("ℕ", "0 ≤ x + 4", Application("Nat.zero_le", dict(a="x + 4")))
    yield weak("ℝ", "0 ≤ x ^ 2", Application("sq_nonneg", dict(a="x")))
    yield weak("ℝ", "0 ≤ (x + y) ^ 2", Application("sq_nonneg", dict(a="x + y")))

    for domain in ("ℕ", "ℝ"):
        yield Case(domain, "A ⊆ A", (Application("Set.Subset.refl", dict(A="A")),))
        yield Case(domain, "A ⊆ C", (Application(
            "Set.Subset.trans", dict(A="A", B="B", C="C"), ("A ⊆ B", "B ⊆ C"),
        ),), ("A ⊆ B", "B ⊆ C") if domain == "ℝ" else ("B ⊆ C",))

    pair = dict(P="x < y", Q="y ≤ z")
    yield Case("ℕ", "x < y ∧ y ≤ z", (
        Application("And.intro", pair, ("x < y", "y ≤ z")),
    ), ("x < y",))
    yield Case("ℝ", "x < y ∨ y ≤ z", (
        Application("Or.inl", pair, ("x < y",)),
        Application("Or.inr", pair, ("y ≤ z",)),
    ), ("y ≤ z",))
    for domain in ("ℕ", "ℝ"):
        yield Case(domain, "x < y ↔ y ≤ z", (Application(
            "Iff.intro", pair, ("x < y → y ≤ z", "y ≤ z → x < y"),
        ),), ("x < y → y ≤ z", "y ≤ z → x < y") if domain == "ℕ" else ())

    # The same type of local evidence may have multiple distinct origins.
    yield Case("ℝ", "x ∈ A", (Application("h0", {}), Application("h1", {})), ("x ∈ A", "x ∈ A"))
    yield Case("ℕ", "y ∈ A", (Application("h0", {}, ("y ∈ B",)),), ("y ∈ B → y ∈ A", "y ∈ B"))
    yield Case("ℝ", "z ∈ B", (Application("h0", dict(t="z"), ("z ∈ A",)),),
               ("∀ t : ℝ, t ∈ A → t ∈ B", "x ∈ A"))
    yield Case("ℕ", "w + 1 ∈ C", (Application("h0", dict(t="w + 1")),),
               ("∀ t : ℕ, t ∈ C",))
