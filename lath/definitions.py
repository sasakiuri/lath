"""Unfold the small total fragment of real functions for local proof checks."""

from dataclasses import replace

from .model import Document, ParseError, Relation
from .terms import Expr, expr


def unfold(doc: Document) -> Document:
    """Expand unary functions in declaration order, retaining source positions."""
    definitions: dict[str, tuple[str, Expr]] = {}

    def expand(value: str, line: int, domain: str) -> Expr:
        def visit(node: Expr) -> Expr:
            if not node.args:
                return node
            if node.op == "cast" and domain != "ℕ":
                raise ParseError(line, value, "a natural source for a cast to the reals")
            if node.op == "call":
                if domain != "ℝ":
                    raise ParseError(
                        line, value, "a natural term without real function applications"
                    )
                if node.value not in definitions:
                    raise ParseError(line, node.value, "a previously defined real function")
                parameter, body = definitions[node.value]
                return body.subst({parameter: visit(node.args[0])})
            return Expr(node.op, node.value, tuple(visit(a) for a in node.args))

        try:
            return visit(expr(value))
        except ParseError:
            raise
        except ValueError as error:
            raise ParseError(line, value, str(error)) from error

    for definition in doc.definitions:
        if definition.name in definitions:
            raise ParseError(definition.line, definition.name, "a fresh definition name")
        body = expand(definition.body, definition.line, "ℝ")
        if body.names() != {definition.parameter}:
            raise ParseError(
                definition.line, definition.body, "a body using exactly its declared parameter"
            )
        definitions[definition.name] = (definition.parameter, body)

    def term(value: str, line: int, domain: str) -> str:
        return str(expand(value, line, domain))

    def relation(rel: Relation, line: int, domain: str) -> Relation:
        left = expand(rel.left, line, domain)
        right = expand(rel.right, line, domain)
        if (left.op == "cast") != (right.op == "cast"):
            raise ParseError(line, str(rel), "two endpoints of the same type")
        return Relation(str(left), rel.op, str(right))

    expanded = []
    for theorem in doc:
        claim = theorem.claim
        names = [
            claim.name,
            *claim.variables,
            *(n for n, _ in claim.assumptions),
            *(n for _, n in claim.quantifiers),
        ]
        for name in names:
            if name in definitions:
                raise ParseError(theorem.line, name, "a name distinct from all definitions")
        expanded.append(
            replace(
                theorem,
                claim=replace(
                    claim,
                    assumptions=tuple(
                        (name, relation(rel, line, claim.domain))
                        for (name, rel), line in zip(claim.assumptions, claim.assumption_lines)
                    ),
                    goal=relation(claim.goal, claim.goal_line, claim.domain),
                ),
                actions=tuple(
                    replace(a, term=term(a.term, a.line, claim.domain)) for a in theorem.actions
                ),
                steps=tuple(
                    replace(
                        s,
                        goal=relation(s.goal, s.line, claim.domain),
                        premise=relation(s.premise, s.premise_line or s.line, claim.domain)
                        if s.premise
                        else None,
                    )
                    for s in theorem.steps
                ),
            )
        )
    return replace(doc, theorems=tuple(expanded))
