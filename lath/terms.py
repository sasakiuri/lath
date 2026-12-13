"""Bounded arithmetic expressions shared by parsing, substitution and proof search."""

from __future__ import annotations

import re
from dataclasses import dataclass, field

_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
_NUMBER = re.compile(r"[0-9]+")
_RESERVED = {"by", "sorry", "admit", "let", "fun", "match", "do", "if", "show", "have"}
_PRECEDENCE = {"+": 1, "*": 2, "^": 3, "call": 4, "cast": 5, "name": 5, "number": 5}
_MAX_DEPTH = 64
_MAX_CHARS = 4096
_MAX_NODES = 511


@dataclass(frozen=True, slots=True)
class Expr:
    op: str
    value: str = ""
    args: tuple[Expr, ...] = ()
    _depth: int = field(init=False, repr=False, compare=False)
    _size: int = field(init=False, repr=False, compare=False)
    _text: str = field(init=False, repr=False, compare=False)

    def __post_init__(self):
        # Apply limits at construction too. A short nested call to f(x) = x * x
        # can otherwise grow exponentially when its body is unfolded.
        if self.op not in _PRECEDENCE or not isinstance(self.args, tuple):
            raise ValueError("invalid term constructor")
        arity = {"name": 0, "number": 0, "call": 1, "cast": 1}.get(self.op, 2)
        if len(self.args) != arity or not all(isinstance(a, Expr) for a in self.args):
            raise ValueError(f"expected {arity} arguments for {self.op}")
        if any(arg.op == "cast" for arg in self.args):
            raise ValueError("a cast must be the entire endpoint of a relation")
        depth = 1 + max((a._depth for a in self.args), default=0)
        size = 1 + sum(a._size for a in self.args)
        if depth > _MAX_DEPTH or size > _MAX_NODES:
            raise ValueError("term exceeds the depth or size limit")
        if self.op in {"name", "call"}:
            if not _NAME.fullmatch(self.value) or self.value in _RESERVED:
                raise ValueError("expected a variable or function name")
        elif self.op == "number":
            if not _NUMBER.fullmatch(self.value):
                raise ValueError("expected a nonnegative integer")
            object.__setattr__(self, "value", self.value.lstrip("0") or "0")
        elif self.value or (self.op == "^" and self.args[1].op != "number"):
            raise ValueError("invalid arithmetic expression")
        if self.op == "^" and self.args[1].value != "2":
            raise ValueError("only the exponent 2 is supported")
        text = self._format()
        if len(text) > _MAX_CHARS:
            raise ValueError("term too long")
        object.__setattr__(self, "_depth", depth)
        object.__setattr__(self, "_size", size)
        object.__setattr__(self, "_text", text)

    def _format(self) -> str:
        def child(arg: Expr, allow_equal: bool = False) -> str:
            prec, parent = _PRECEDENCE[arg.op], _PRECEDENCE[self.op]
            return str(arg) if prec > parent or (allow_equal and prec == parent) else f"({arg})"

        if not self.args:
            return self.value
        if self.op == "call":
            return f"{self.value} {child(self.args[0])}"
        if self.op == "cast":
            operand = self.args[0]
            # Lean can elaborate an untyped numeral directly in the codomain.
            source = child(operand, True) if operand.names() else f"({operand} : ℕ)"
            return f"(↑{source} : ℝ)"
        left, right = self.args
        return f"{child(left, self.op != '^')} {self.op} {child(right)}"

    def __str__(self) -> str:
        return self._text

    def names(self) -> set[str]:
        if self.op == "name":
            return {self.value}
        return {name for arg in self.args for name in arg.names()}

    def subst(self, values: dict[str, Expr]) -> Expr:
        """Simultaneous substitution. Terms contain no binders."""
        if not self.args:
            return values.get(self.value, self) if self.op == "name" else self
        return Expr(self.op, self.value, tuple(arg.subst(values) for arg in self.args))


def match(pattern: Expr, actual: Expr, bindings: dict[str, Expr]) -> dict[str, Expr] | None:
    """Extend bindings without mutating them, even on a partial match."""
    result = bindings.copy()

    def visit(p: Expr, a: Expr) -> bool:
        if p.op == "name":
            return result.setdefault(p.value, a) == a
        return (
            p.op == a.op and p.value == a.value and all(visit(x, y) for x, y in zip(p.args, a.args))
        )

    return result if visit(pattern, actual) else None


def expr(text: str) -> Expr:
    """Parse a single term. Any unrecognized character remains a token and fails."""
    if len(text) > _MAX_CHARS:
        raise ValueError("term too long")
    tokens = iter(re.findall(r"[A-Za-z][A-Za-z0-9_]*|[0-9]+|[^ \t]", text))
    current = next(tokens, "")

    def advance() -> str:
        nonlocal current
        token = current
        current = next(tokens, "")
        return token

    def atom(depth: int, *, cast_source=False) -> Expr:
        token = advance()
        if token == "(":
            if depth >= _MAX_DEPTH:
                raise ValueError("too many nested parentheses")
            if current == "↑":
                advance()
                operand = atom(depth + 1, cast_source=True)
                if advance() != ":" or advance() != "ℝ" or advance() != ")":
                    raise ValueError("expected (↑n : ℝ) or (↑(n + 1) : ℝ)")
                return Expr("cast", args=(operand,))
            inner = addition(depth + 1)
            if cast_source and current == ":":
                advance()
                if advance() != "ℕ":
                    raise ValueError("expected a natural source for this cast")
            if advance() != ")":
                raise ValueError("expected ')'")
            return inner
        return Expr("number" if _NUMBER.fullmatch(token) else "name", token)

    def power(depth: int) -> Expr:
        base = atom(depth)
        if base.op == "name" and (
            current == "(" or _NAME.fullmatch(current) or _NUMBER.fullmatch(current)
        ):
            base = Expr("call", base.value, (atom(depth),))
        if current == "^":
            advance()
            return Expr("^", args=(base, atom(depth)))
        return base

    def product(depth: int) -> Expr:
        left = power(depth)
        while current in {"*", "×", "·"}:
            advance()
            left = Expr("*", args=(left, power(depth)))
        return left

    def addition(depth: int) -> Expr:
        left = product(depth)
        while current == "+":
            advance()
            left = Expr("+", args=(left, product(depth)))
        return left

    result = addition(0)
    if current:
        raise ValueError(f"unexpected token {current!r}")
    return result
