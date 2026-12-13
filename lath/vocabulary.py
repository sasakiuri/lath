"""Mathematical methods constrain the last inference of a checked derivation.

The reverse index proposes a reading of an explicit term. Only reconstruction
in the step's actual scope can authorize that reading on import.
"""

_METHODS = {
    "reflexivity": ("rfl", "le_refl"),
    "symmetry": ("Eq.symm",),
    "transitivity": ("Eq.trans", "lt_trans", "le_trans", "lt_of_le_of_lt", "lt_of_lt_of_le"),
    "congruence": ("congr",),
    "algebraic normalization": ("normalization",),
    "weakening a strict inequality": ("le_of_lt",),
    "weakening equality to an inequality": ("le_of_eq",),
    "commutativity of addition": ("add_comm",),
    "commutativity of multiplication": ("mul_comm",),
    "associativity of addition": ("add_assoc",),
    "associativity of multiplication": ("mul_assoc",),
    "exchanging the first two summands": ("add_left_comm",),
    "exchanging the last two summands": ("add_right_comm",),
    "exchanging the first two factors": ("mul_left_comm",),
    "exchanging the last two factors": ("mul_right_comm",),
    "doubling": ("two_mul", "mul_two"),
    "definition of a square": ("pow_two",),
    "left distributivity": ("mul_add",),
    "right distributivity": ("add_mul",),
    "additive identity": ("add_zero", "zero_add"),
    "multiplicative identity": ("mul_one", "one_mul"),
    "multiplication by zero": ("mul_zero", "zero_mul"),
    "positivity of one": ("zero_lt_one",),
    "nonnegativity of one": ("zero_le_one",),
    "adding one": ("lt_add_one",),
    "adding a positive quantity": ("lt_add_of_pos_right", "lt_add_of_pos_left"),
    "adding a nonnegative quantity": ("le_add_of_nonneg_right", "le_add_of_nonneg_left"),
    "monotonicity of addition": ("add_le_add",),
    "strict monotonicity of addition": (
        "add_lt_add",
        "add_lt_add_of_le_of_lt",
        "add_lt_add_of_lt_of_le",
    ),
    "multiplication by a nonnegative quantity": (
        "mul_le_mul_of_nonneg_left",
        "mul_le_mul_of_nonneg_right",
    ),
    "multiplication by a positive quantity": ("mul_lt_mul_of_pos_left", "mul_lt_mul_of_pos_right"),
    "positivity of a sum": ("add_pos",),
    "nonnegativity of a sum": ("add_nonneg",),
    "positivity of a product": ("mul_pos",),
    "nonnegativity of a product": ("mul_nonneg",),
    "nonnegativity of squares": ("sq_nonneg", "mul_self_nonneg"),
    "nonnegativity of natural numbers": ("Nat.zero_le",),
    "monotonicity of the successor": ("Nat.succ_le_succ",),
    "order preservation under the natural embedding": ("Nat.cast_lt.mpr", "Nat.cast_le.mpr"),
    "order reflection under the natural embedding": ("Nat.cast_lt.mp", "Nat.cast_le.mp"),
    "equality preservation under the natural embedding": ("Nat.cast_inj.mpr",),
    "injectivity of the natural embedding": ("Nat.cast_inj.mp",),
}

METHODS = {name: frozenset(heads) for name, heads in _METHODS.items()}
_METHOD_BY_RULE = {head: name for name, heads in METHODS.items() for head in heads}


def method_for(proof: str, origin: str = "") -> str | None:
    if origin in {"assumption", "previous declaration"}:
        return None
    if origin == "normalization":
        return "algebraic normalization"
    head = proof.partition(" ")[0]
    if head in {"congrArg", "congrFun"}:
        return "algebraic normalization"
    # Normalization is a search strategy. It is never a Lean constant.
    return _METHOD_BY_RULE.get(head) if head != "normalization" else None
