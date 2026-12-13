"""Public N03 controls for the chosen inference and each required premise."""

from collections.abc import Iterator

from tools.spec_catalog import METHODS, method_source


# Each goal is provable in the original context by a different inference,
# sometimes just by citing a single assumption. A named method cannot fall
# back to that inference. Keep the original variables, domain and all facts.
_INAPPLICABLE = {
    "reflexivity": "x + 0 = x",
    "symmetry": "y = x",
    "transitivity": "x ≤ y",
    "congruence": "x + z = z + x",
    "weakening a strict inequality": "x ≤ x",
    "weakening equality to an inequality": "x ≤ x + 1",
    "algebraic normalization": "x + y ≤ x + y",
    "commutativity of addition": "x + y = x + y",
    "commutativity of multiplication": "x * y = x * y",
    "associativity of addition": "x + (y + z) = x + y + z",
    "associativity of multiplication": "x * (y * z) = x * y * z",
    "exchanging the first two summands": "x + y + z = x + z + y",
    "exchanging the last two summands": "x + (y + z) = y + (x + z)",
    "exchanging the first two factors": "x * y * z = x * z * y",
    "exchanging the last two factors": "x * (y * z) = y * (x * z)",
    "doubling": "x + x = 2 * x",
    "definition of a square": "x * x = x ^ 2",
    "left distributivity": "(x + y) * z = x * z + y * z",
    "right distributivity": "x * (y + z) = x * y + x * z",
    "additive identity": "x = x + 0",
    "multiplicative identity": "x = x * 1",
    "multiplication by zero": "0 = x * 0",
    "positivity of one": "x < x + 1",
    "nonnegativity of one": "0 ≤ 0",
    "adding one": "0 < 1",
    "adding a positive quantity": "0 < y",
    "adding a nonnegative quantity": "0 ≤ y",
    "monotonicity of addition": "z ≤ w",
    "strict monotonicity of addition": "x < y",
    "multiplication by a nonnegative quantity": "0 ≤ x",
    "multiplication by a positive quantity": "0 < x",
    "positivity of a sum": "0 < x * y",
    "nonnegativity of a sum": "0 ≤ x * y",
    "positivity of a product": "0 < x + y",
    "nonnegativity of a product": "0 ≤ x + y",
    "nonnegativity of squares": "0 ≤ 1",
    "nonnegativity of natural numbers": "x ≤ x",
    "monotonicity of the successor": "x ≤ y",
    "order preservation under the natural embedding": "x < y",
    "order reflection under the natural embedding": "(↑x : ℝ) ≤ (↑y : ℝ)",
    "equality preservation under the natural embedding": "x = y",
    "injectivity of the natural embedding": "(↑x : ℝ) = (↑y : ℝ)",
}

# Reverse each comparison, including sign conditions. Reversing equality
# would be equivalent, so change one endpoint instead. Keep casts in place.
_WRONG = {
    "x = y": "x = z",
    "y = x": "y = z",
    "x < y": "y < x",
    "y < z": "z < y",
    "z < w": "w < z",
    "x ≤ y": "y ≤ x",
    "y ≤ z": "z ≤ y",
    "z ≤ w": "w ≤ z",
    "0 < x": "x < 0",
    "0 < y": "y < 0",
    "0 ≤ x": "x ≤ 0",
    "0 ≤ y": "y ≤ 0",
    "(↑x : ℝ) ≤ (↑y : ℝ)": "(↑y : ℝ) ≤ (↑x : ℝ)",
    "(↑x : ℝ) = (↑y : ℝ)": "(↑x : ℝ) = (↑z : ℝ)",
}

# The resolver already checks these four methods before completion starts.
_RESOLUTION_ERRORS = {
    "reflexivity": "proof.reflexivity",
    "adding one": "proof.adding_one",
    "nonnegativity of natural numbers": "proof.natural",
    "monotonicity of the successor": "proof.successor",
}


def _replace(source: str, old: str, new: str) -> str:
    if old == new or source.count(old) != 1:
        raise ValueError(f"Expected one changed line for {old!r}")
    return source.replace(old, new, 1)


def inapplicable() -> Iterator[tuple[str, str]]:
    """Change only the conclusion of each catalog application."""
    if _INAPPLICABLE.keys() != METHODS.keys():
        raise ValueError("Method catalog and inapplicable goals disagree")
    for method, case in METHODS.items():
        goal = _INAPPLICABLE[method]
        yield method, _replace(method_source(method), f"  show {case.goal}\n", f"  show {goal}\n")


def damaged() -> Iterator[tuple[str, int, str, str]]:
    """Remove or replace one premise without renumbering the other binders."""
    for method, case in METHODS.items():
        source = method_source(method)
        for index, premise in enumerate(case.premises):
            prefix = f"  assume h{index} : "
            line = f"{prefix}{premise}\n"
            yield method, index, "missing", _replace(source, line, "")
            yield method, index, "wrong", _replace(source, line, f"{prefix}{_WRONG[premise]}\n")


def expected_error(method: str, variant: str, index: int | None = None) -> str:
    """Return the exact diagnostic for a public negative control."""
    case = METHODS[method]
    if variant == "inapplicable":
        if index is not None:
            raise ValueError("An inapplicable goal has no premise index")
    elif variant in ("missing", "wrong"):
        if index not in range(len(case.premises)):
            raise ValueError(f"Unknown premise {index} for {method!r}")
    else:
        raise ValueError(f"Unknown completion variant {variant!r}")
    return _RESOLUTION_ERRORS.get(method, "derive.unresolved")
