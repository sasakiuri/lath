"""Closed v1 mathematical signatures and public method pairs.

A specification table for already resolved operands. It neither elaborates Lean
instances nor certifies applications. See docs/specification/catalog.md.
"""

from dataclasses import dataclass
from itertools import product

DOMAINS = ("ℕ", "ℝ")
ALIASES = {
    "calc": "calculation",
    "case lt": "case strict inequality",
    "case eq": "case equality",
    "case succ": "case successor",
    "by auto": "by automatic reasoning",
    "<=": "≤",
    "×": "*",
    "·": "*",
}


def _signatures(domains) -> dict[tuple[str, ...], str]:
    signatures = {
        ("⊥",): "Prop",
        ("¬", "Prop"): "Prop",
        ("↑", "ℕ"): "ℝ",
    }
    for op in ("∧", "∨", "→", "↔"):
        signatures[op, "Prop", "Prop"] = "Prop"
    for t in domains:
        for op in ("+", "*"):
            signatures[op, t, t] = t
        signatures["^ 2", t] = t
        for op in ("<", "≤", "="):
            signatures[op, t, t] = "Prop"
        for op in ("∀", "∃"):
            signatures[op, t, "Prop"] = "Prop"
        s = f"Set {t}"
        signatures["∈", t, s] = "Prop"
        for op in ("=", "⊆"):
            signatures[op, s, s] = "Prop"
        for op in ("∩", "∪"):
            signatures[op, s, s] = s
        signatures["apply", f"{t} → Prop", t] = "Prop"
    for t, u in product(domains, repeat=2):
        f = f"{t} → {u}"
        signatures["apply", f, t] = u
        signatures["=", f, f] = "Prop"
        for v in domains:
            signatures["∘", f"{u} → {v}", f] = f"{t} → {v}"
    return signatures


# The public v1 fixture roster is frozen. The preview extends the same
# signatures to integer arguments, with explicit cast destinations.
SIGNATURES = _signatures(DOMAINS)
PREVIEW_DOMAINS = (*DOMAINS, "ℤ", "ℚ")
PREVIEW_SIGNATURES = {
    **_signatures(PREVIEW_DOMAINS),
    **{("-", t, t): t for t in PREVIEW_DOMAINS},
    **{("≠", t, t): "Prop" for t in PREVIEW_DOMAINS},
    ("neg", "ℤ"): "ℤ",
    ("neg", "ℚ"): "ℚ",
    ("↑ℚ", "ℤ"): "ℚ",
    ("↑", "ℚ"): "ℝ",
    ("/", "ℚ", "ℚ"): "ℚ",
    ("↑ℤ", "ℕ"): "ℤ",
    ("abs", "ℝ"): "ℝ",
    ("max", "ℝ", "ℝ"): "ℝ",
    ("/", "ℝ", "ℝ"): "ℝ",
}


def operation(symbol: str, *types: str) -> str:
    """Resolve an operator with explicit operand types, without coercion."""
    key = (ALIASES.get(symbol, symbol), *types)
    if key not in SIGNATURES:
        raise ValueError(f"Unsupported signature {symbol}({', '.join(types)})")
    return SIGNATURES[key]


def numeral_type(*constraints: str, scalar_binders: tuple[str, ...] = ()) -> str:
    """Combine operand, annotation and expected types for one scalar literal.

    The only fallback, for a standalone numeric formula, uses its in-scope
    scalar binders. A cast separates the constraints of its input and result.
    """
    domains = set(constraints or scalar_binders)
    if len(domains) != 1 or not domains.issubset(DOMAINS):
        raise ValueError("Require a unique numeric type ℕ or ℝ")
    return next(iter(domains))


@dataclass(frozen=True)
class Method:
    """One fixed application. Omit the last premise or use the wrong goal."""

    goal: str
    proof: str
    premises: tuple[str, ...] = ()
    wrong_goal: str = ""
    domain: str = "ℝ"


def method_source(phrase: str, *, reject: bool = False) -> str:
    case = METHODS[phrase]
    goal = case.wrong_goal if reject and case.wrong_goal else case.goal
    premises = case.premises[:-1] if reject else case.premises
    facts = "".join(f"  assume h{i} : {p}\n" for i, p in enumerate(premises))
    return (
        f"theorem result\n  let x, y, z, w ∈ {case.domain}\n{facts}"
        f"  show {goal}\nproof\n  by {phrase}\nend\n"
    )


# Extend the preview without changing the frozen public method pairs.
SIGNED_METHODS = (
    "multiplication by a nonpositive quantity",
    "multiplication by a negative quantity",
    "multiplication of inequalities",
)

# Expected evidence is written directly, without importing the compiler's rules.
METHODS = {
    "reflexivity": Method("x = x", "rfl", wrong_goal="x < x"),
    "symmetry": Method("x = y", "Eq.symm h0", ("y = x",)),
    "transitivity": Method("x < z", "lt_of_le_of_lt h0 h1", ("x ≤ y", "y < z")),
    "congruence": Method("x + z = y + z", "congr (congrArg Add.add h0) rfl", ("x = y",)),
    "weakening a strict inequality": Method("x ≤ y", "le_of_lt h0", ("x < y",)),
    "weakening equality to an inequality": Method("x ≤ y", "le_of_eq h0", ("x = y",)),
    "algebraic normalization": Method(
        "x + y + 0 = y + x", "Eq.trans (add_zero (x + y)) (Eq.symm (add_comm y x))",
        wrong_goal="x + y + 1 = y + x",
    ),
    "commutativity of addition": Method("x + y = y + x", "add_comm x y", wrong_goal="x + y = x + y"),
    "commutativity of multiplication": Method(
        "x * y = y * x", "mul_comm x y", wrong_goal="x * y = x * y",
    ),
    "associativity of addition": Method(
        "x + y + z = x + (y + z)", "add_assoc x y z", wrong_goal="x + (y + z) = x + y + z",
    ),
    "associativity of multiplication": Method(
        "x * y * z = x * (y * z)", "mul_assoc x y z", wrong_goal="x * (y * z) = x * y * z",
    ),
    "exchanging the first two summands": Method(
        "x + (y + z) = y + (x + z)", "add_left_comm x y z", wrong_goal="x + y + z = x + z + y",
    ),
    "exchanging the last two summands": Method(
        "x + y + z = x + z + y", "add_right_comm x y z", wrong_goal="x + (y + z) = y + (x + z)",
    ),
    "exchanging the first two factors": Method(
        "x * (y * z) = y * (x * z)", "mul_left_comm x y z", wrong_goal="x * y * z = x * z * y",
    ),
    "exchanging the last two factors": Method(
        "x * y * z = x * z * y", "mul_right_comm x y z", wrong_goal="x * (y * z) = y * (x * z)",
    ),
    "doubling": Method("2 * x = x + x", "two_mul x", wrong_goal="2 * x = x * x"),
    "definition of a square": Method("x ^ 2 = x * x", "pow_two x", wrong_goal="x ^ 2 = x + x"),
    "left distributivity": Method(
        "x * (y + z) = x * y + x * z", "mul_add x y z", wrong_goal="x * (y + z) = x * y + z",
    ),
    "right distributivity": Method(
        "(x + y) * z = x * z + y * z", "add_mul x y z", wrong_goal="(x + y) * z = x + y * z",
    ),
    "additive identity": Method("x + 0 = x", "add_zero x", wrong_goal="x + 1 = x"),
    "multiplicative identity": Method("x * 1 = x", "mul_one x", wrong_goal="x * 0 = x"),
    "multiplication by zero": Method("x * 0 = 0", "mul_zero x", wrong_goal="x * 1 = 0"),
    "positivity of one": Method("0 < 1", "zero_lt_one", wrong_goal="0 < 0", domain="ℕ"),
    "nonnegativity of one": Method("0 ≤ 1", "zero_le_one", wrong_goal="0 ≤ 0", domain="ℕ"),
    "adding one": Method("x < x + 1", "lt_add_one x", wrong_goal="x < x + 0"),
    "adding a positive quantity": Method("x < x + y", "lt_add_of_pos_right x h0", ("0 < y",)),
    "adding a nonnegative quantity": Method("x ≤ x + y", "le_add_of_nonneg_right h0", ("0 ≤ y",)),
    "monotonicity of addition": Method("x + z ≤ y + w", "add_le_add h0 h1", ("x ≤ y", "z ≤ w")),
    "strict monotonicity of addition": Method(
        "x + z < y + w", "add_lt_add h0 h1", ("x < y", "z < w"),
    ),
    "multiplication by a nonnegative quantity": Method(
        "x * y ≤ x * z", "mul_le_mul_of_nonneg_left h0 h1", ("y ≤ z", "0 ≤ x"),
    ),
    "multiplication by a positive quantity": Method(
        "x * y < x * z", "mul_lt_mul_of_pos_left h0 h1", ("y < z", "0 < x"),
    ),
    "positivity of a sum": Method("0 < x + y", "add_pos h0 h1", ("0 < x", "0 < y")),
    "nonnegativity of a sum": Method("0 ≤ x + y", "add_nonneg h0 h1", ("0 ≤ x", "0 ≤ y")),
    "positivity of a product": Method("0 < x * y", "mul_pos h0 h1", ("0 < x", "0 < y")),
    "nonnegativity of a product": Method("0 ≤ x * y", "mul_nonneg h0 h1", ("0 ≤ x", "0 ≤ y")),
    "nonnegativity of squares": Method("0 ≤ x ^ 2", "sq_nonneg x", wrong_goal="0 < x ^ 2"),
    "nonnegativity of natural numbers": Method(
        "0 ≤ x", "Nat.zero_le _", wrong_goal="0 < x", domain="ℕ",
    ),
    "monotonicity of the successor": Method(
        "x + 1 ≤ y + 1", "Nat.succ_le_succ h0", ("x ≤ y",), domain="ℕ",
    ),
    "order preservation under the natural embedding": Method(
        "(↑x : ℝ) < (↑y : ℝ)", "Nat.cast_lt.mpr h0", ("x < y",), domain="ℕ",
    ),
    "order reflection under the natural embedding": Method(
        "x ≤ y", "Nat.cast_le.mp h0", ("(↑x : ℝ) ≤ (↑y : ℝ)",), domain="ℕ",
    ),
    "equality preservation under the natural embedding": Method(
        "(↑x : ℝ) = (↑y : ℝ)", "Nat.cast_inj.mpr h0", ("x = y",), domain="ℕ",
    ),
    "injectivity of the natural embedding": Method(
        "x = y", "Nat.cast_inj.mp h0", ("(↑x : ℝ) = (↑y : ℝ)",), domain="ℕ",
    ),
}
