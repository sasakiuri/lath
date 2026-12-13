"""Goal-directed applications of Lean lemmas over the naturals and reals.

The conclusion must determine every argument, including all implicit terms.
Only the caller can supply proofs of premises. Matching never certifies a goal.
"""

from collections.abc import Iterator
from dataclasses import dataclass

from .model import Relation
from .terms import Expr, expr, match


@dataclass(frozen=True)
class RuleApplication:
    name: str
    args: tuple[str, ...]
    premises: tuple[Relation, ...]
    meaning: str
    bindings: dict[str, str]
    structure: str


@dataclass(frozen=True)
class _Pattern:
    left: Expr
    op: str
    right: Expr

    def instantiate(self, bindings: dict[str, Expr]) -> Relation:
        return Relation(str(self.left.subst(bindings)), self.op, str(self.right.subst(bindings)))


@dataclass(frozen=True)
class _Lemma:
    name: str
    conclusion: _Pattern
    parameters: str
    meaning: str
    structure: str
    premises: tuple[_Pattern, ...]


def _pattern(text: str) -> _Pattern:
    for op in ("=", "<", "≤"):
        left, sep, right = text.partition(f" {op} ")
        if sep:
            return _Pattern(expr(left), op, expr(right))
    raise ValueError(f"invalid rule pattern {text!r}")


def _lemma(
    name: str, conclusion: str, parameters: str, meaning: str, structure: str, *premises: str
) -> _Lemma:
    return _Lemma(
        name,
        _pattern(conclusion),
        parameters,
        meaning,
        structure,
        tuple(_pattern(p) for p in premises),
    )


# Single-letter parameters list the explicit term arguments in Lean order.
# Variables that appear only in the patterns are inferred by Lean.
_SQUARE = (
    "Semiring, LinearOrder, IsRightCancelAdd, ZeroLEOneClass, ExistsAddOfLE, "
    "PosMulMono, AddLeftStrictMono"
)

# fmt: off
_LEMMAS = (
    _lemma("add_comm", "a + b = b + a", "ab", "commutativity of addition", "AddCommMagma"),
    _lemma("mul_comm", "a * b = b * a", "ab", "commutativity of multiplication", "CommMagma"),
    _lemma("add_assoc", "a + b + c = a + (b + c)", "abc", "associativity of addition",
           "AddSemigroup"),
    _lemma("mul_assoc", "a * b * c = a * (b * c)", "abc", "associativity of multiplication",
           "Semigroup"),
    _lemma("add_left_comm", "a + (b + c) = b + (a + c)", "abc", "exchange the first two summands",
           "AddCommSemigroup"),
    _lemma("add_right_comm", "a + b + c = a + c + b", "abc", "exchange the last two summands",
           "AddCommSemigroup"),
    _lemma("mul_left_comm", "a * (b * c) = b * (a * c)", "abc", "exchange the first two factors",
           "CommSemigroup"),
    _lemma("mul_right_comm", "a * b * c = a * c * b", "abc", "exchange the last two factors",
           "CommSemigroup"),
    _lemma("two_mul", "2 * n = n + n", "n", "left multiplication by two doubles a term",
           "NonAssocSemiring"),
    _lemma("mul_two", "n * 2 = n + n", "n", "right multiplication by two doubles a term",
           "NonAssocSemiring"),
    _lemma("pow_two", "a ^ 2 = a * a", "a", "a square is a product of equal factors", "Monoid"),
    _lemma("mul_add", "a * (b + c) = a * b + a * c", "abc", "left distributivity",
           "Mul, Add, LeftDistribClass"),
    _lemma("add_mul", "(a + b) * c = a * c + b * c", "abc", "right distributivity",
           "Mul, Add, RightDistribClass"),
    _lemma("add_zero", "a + 0 = a", "a", "adding zero on the right", "AddZeroClass"),
    _lemma("zero_add", "0 + a = a", "a", "adding zero on the left", "AddZeroClass"),
    _lemma("mul_one", "a * 1 = a", "a", "multiplying by one on the right", "MulOneClass"),
    _lemma("one_mul", "1 * a = a", "a", "multiplying by one on the left", "MulOneClass"),
    _lemma("zero_mul", "0 * a = 0", "a", "zero times any number is zero", "MulZeroClass"),
    _lemma("mul_zero", "a * 0 = 0", "a", "any number times zero is zero", "MulZeroClass"),
    _lemma("zero_lt_one", "0 < 1", "", "one is positive",
           "Zero, One, PartialOrder, ZeroLEOneClass, NeZero 1"),
    _lemma("zero_le_one", "0 ≤ 1", "", "one is nonnegative", "Zero, One, LE, ZeroLEOneClass"),
    _lemma("lt_add_one", "a < a + 1", "a", "adding one strictly increases a number",
           "One, AddZeroClass, PartialOrder, ZeroLEOneClass, NeZero 1, AddLeftStrictMono"),
    _lemma("lt_add_of_pos_right", "a < a + b", "a", "a positive right summand increases the sum",
           "AddZeroClass, LT, AddLeftStrictMono", "0 < b"),
    _lemma("lt_add_of_pos_left", "a < b + a", "a", "a positive left summand increases the sum",
           "AddZeroClass, LT, AddRightStrictMono", "0 < b"),
    _lemma("le_add_of_nonneg_right", "a ≤ a + b", "", "adding a nonnegative right summand",
           "AddZeroClass, LE, AddLeftMono", "0 ≤ b"),
    _lemma("le_add_of_nonneg_left", "a ≤ b + a", "", "adding a nonnegative left summand",
           "AddZeroClass, LE, AddRightMono", "0 ≤ b"),
    _lemma("add_le_add", "a + c ≤ b + d", "", "addition preserves order",
           "Add, Preorder, AddLeftMono, AddRightMono", "a ≤ b", "c ≤ d"),
    _lemma("add_lt_add", "a + c < b + d", "", "addition preserves strict order",
           "Add, Preorder, AddLeftStrictMono, AddRightStrictMono", "a < b", "c < d"),
    _lemma("add_lt_add_of_le_of_lt", "a + c < b + d", "", "the second comparison is strict",
           "Add, Preorder, AddLeftStrictMono, AddRightMono", "a ≤ b", "c < d"),
    _lemma("add_lt_add_of_lt_of_le", "a + c < b + d", "", "the first comparison is strict",
           "Add, Preorder, AddLeftMono, AddRightStrictMono", "a < b", "c ≤ d"),
    _lemma("mul_le_mul_of_nonneg_left", "a * b ≤ a * c", "",
           "multiply on the left by a nonnegative factor",
           "Mul, Zero, Preorder, PosMulMono", "b ≤ c", "0 ≤ a"),
    _lemma("mul_le_mul_of_nonneg_right", "b * a ≤ c * a", "",
           "multiply on the right by a nonnegative factor",
           "Mul, Zero, Preorder, MulPosMono", "b ≤ c", "0 ≤ a"),
    _lemma("mul_lt_mul_of_pos_left", "a * b < a * c", "",
           "multiply on the left by a positive factor",
           "Mul, Zero, Preorder, PosMulStrictMono", "b < c", "0 < a"),
    _lemma("mul_lt_mul_of_pos_right", "b * a < c * a", "",
           "multiply on the right by a positive factor",
           "Mul, Zero, Preorder, MulPosStrictMono", "b < c", "0 < a"),
    _lemma("add_pos", "0 < a + b", "", "sum of positive numbers",
           "AddZeroClass, Preorder, AddLeftStrictMono", "0 < a", "0 < b"),
    _lemma("add_nonneg", "0 ≤ a + b", "", "sum of nonnegative numbers",
           "AddZeroClass, Preorder, AddLeftMono", "0 ≤ a", "0 ≤ b"),
    _lemma("mul_pos", "0 < a * b", "", "product of positive numbers",
           "MulZeroClass, Preorder, PosMulStrictMono", "0 < a", "0 < b"),
    _lemma("mul_nonneg", "0 ≤ a * b", "", "product of nonnegative numbers",
           "MulZeroClass, Preorder, PosMulMono", "0 ≤ a", "0 ≤ b"),
    _lemma("sq_nonneg", "0 ≤ a ^ 2", "a", "squares are nonnegative", _SQUARE),
    _lemma("mul_self_nonneg", "0 ≤ a * a", "a", "a number times itself is nonnegative", _SQUARE),
)
# fmt: on
HEADS = frozenset(lemma.name for lemma in _LEMMAS)


def _argument(value: Expr) -> str:
    return str(value) if value.op in ("number", "name") else f"({value})"


def applications(goal: Relation, domain: str, spend=None) -> Iterator[RuleApplication]:
    """Match both sides of the goal without normalizing away the requested proof."""
    if domain not in ("ℝ", "ℕ"):
        return
    left, right = expr(goal.left), expr(goal.right)
    for lemma in _LEMMAS:
        if spend:
            spend()
        pattern = lemma.conclusion
        if pattern.op != goal.op:
            continue
        values = match(pattern.left, left, {})
        if values is None:
            continue
        values = match(pattern.right, right, values)
        if values is not None:
            yield RuleApplication(
                name=lemma.name,
                args=tuple(_argument(values[p]) for p in lemma.parameters),
                premises=tuple(p.instantiate(values) for p in lemma.premises),
                meaning=lemma.meaning,
                bindings={k: str(v) for k, v in values.items()},
                structure=lemma.structure,
            )
