"""Produce Lean proofs by normalizing bounded sums and products on both sides."""

from collections.abc import Callable
from dataclasses import dataclass

from .algebra import applications
from .model import Relation
from .terms import Expr, expr

_ZERO, _ONE, _TWO = expr("0"), expr("1"), expr("2")


class _NoNormalization(Exception):
    """Stop if an intermediate expression or proof exceeds the supported fragment."""


@dataclass(frozen=True)
class _Proof:
    start: Expr
    end: Expr
    term: str = ""  # An unchanged subtree needs no explicit proof.

    @property
    def goal(self) -> Relation:
        return Relation(str(self.start), "=", str(self.end))


def _binary(op: str, x: Expr, y: Expr) -> Expr:
    try:
        return Expr(op, args=(x, y))
    except ValueError as error:
        raise _NoNormalization from error


def _rewrite(term: Expr) -> tuple[str, Expr] | None:
    """Remove units, expand products over sums, then right-associate and sort."""
    op = term.op
    if op not in {"+", "*", "^"}:
        return None
    a, b = term.args
    if op == "^":  # The expression language permits only a square.
        return "pow_two", _binary("*", a, a)
    if op == "+":
        if a == _ZERO:
            return "zero_add", b
        if b == _ZERO:
            return "add_zero", a
    else:
        if a == _ZERO:
            return "zero_mul", _ZERO
        if b == _ZERO:
            return "mul_zero", _ZERO
        if a == _ONE:
            return "one_mul", b
        if b == _ONE:
            return "mul_one", a
        if a == _TWO:
            return "two_mul", _binary("+", b, b)
        if b == _TWO:
            return "mul_two", _binary("+", a, a)
        if a.op == "+":
            x, y = a.args
            return "add_mul", _binary("+", _binary("*", x, b), _binary("*", y, b))
        if b.op == "+":
            x, y = b.args
            return "mul_add", _binary("+", _binary("*", a, x), _binary("*", a, y))

    prefix = "add" if op == "+" else "mul"
    if a.op == op:
        x, y = a.args
        return prefix + "_assoc", _binary(op, x, _binary(op, y, b))
    if b.op == op:
        x, y = b.args
        if str(a) > str(x):
            return prefix + "_left_comm", _binary(op, x, _binary(op, a, y))
    elif str(a) > str(b):
        return prefix + "_comm", _binary(op, b, a)
    return None


def _argument(x: Expr) -> str:
    return str(x) if not x.args else f"({x})"


class _Derivation:
    def __init__(self, spend: Callable[[], None]):
        self.spend = spend
        self.trace: list[dict] = []

    def step(self, start: Expr, end: Expr, term: str, meaning: str, *premises: _Proof) -> _Proof:
        self.spend()
        if len(self.trace) >= 128 or len(term) > 4096:
            raise _NoNormalization
        proof = _Proof(start, end, term)
        self.trace.append(
            {
                "rule": term.split()[0],
                "goal": str(proof.goal),
                "meaning": meaning,
                "premises": [str(p.goal) for p in premises],
                "evidence": [p.term for p in premises],
                "term": term,
            }
        )
        return proof

    def chain(self, first: _Proof, second: _Proof) -> _Proof:
        if not first.term:
            return second
        if not second.term:
            return first
        term = f"Eq.trans ({first.term}) ({second.term})"
        return self.step(
            first.start, second.end, term, f"Chain through {first.end}.", first, second
        )

    def lift(self, term: Expr, left: _Proof, right: _Proof) -> _Proof:
        """Replace one or both arguments by equals using ordinary congruence."""
        if not left.term and not right.term:
            return _Proof(term, term)
        result = _binary(term.op, left.end, right.end)
        fn = "Add.add" if term.op == "+" else "Mul.mul"
        if left.term and right.term:
            proof = f"congr (congrArg {fn} ({left.term})) ({right.term})"
        elif left.term:
            proof = f"congrFun (congrArg {fn} ({left.term})) {_argument(right.end)}"
        else:
            proof = f"congrArg ({fn} {_argument(left.end)}) ({right.term})"
        premises = [p for p in (left, right) if p.term]
        return self.step(term, result, proof, "Replace equal subexpressions.", *premises)

    def normalize(self, term: Expr) -> _Proof:
        prefix = _Proof(term, term)
        if term.op in {"+", "*"}:
            left, right = term.args
            prefix = self.lift(term, self.normalize(left), self.normalize(right))
        rewrite = _rewrite(prefix.end)
        if rewrite is None:
            return prefix
        name, end = rewrite
        target = Relation(str(prefix.end), "=", str(end))
        # Every unconditional rule used here has the same signature over ℕ and ℝ.
        rule = next(
            (r for r in applications(target, "ℝ") if r.name == name and not r.premises), None
        )
        if rule is None:
            raise _NoNormalization
        proof = self.step(prefix.end, end, " ".join((name, *rule.args)), rule.meaning)
        return self.chain(prefix, self.chain(proof, self.normalize(end)))


def normalize_equality(goal: Relation, spend: Callable[[], None]) -> tuple[str, list[dict]] | None:
    """Return an explicit proof only when both normal forms agree."""
    if goal.op != "=":
        return None
    derivation = _Derivation(spend)
    left, right = expr(goal.left), expr(goal.right)
    try:
        if left == right:
            proof = derivation.step(left, right, "rfl", "Both expressions are identical.")
        else:
            first = derivation.normalize(left)
            second = derivation.normalize(right)
            if first.end != second.end:
                return None
            proof = first
            if second.term:
                reverse = derivation.step(
                    second.end,
                    right,
                    f"Eq.symm ({second.term})",
                    "Reverse the right normalization.",
                    second,
                )
                proof = derivation.chain(first, reverse)
        # The proof must fit the same nesting limit as explicit source arguments.
        depth = 0
        for char in proof.term:
            depth += (char == "(") - (char == ")")
            if depth > 64:
                return None
        derivation.trace[-1]["goal"] = str(goal)
        return proof.term, derivation.trace
    except _NoNormalization:
        return None
