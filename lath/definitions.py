"""Unfold the small total fragment of real functions for local proof checks."""

from dataclasses import replace

from .model import Document, ParseError, Relation


def unfold(doc: Document) -> Document:
    """Substitute the argument into f(x) = x + 1 + …, retaining source positions."""
    definitions = {}
    for definition in doc.definitions:
        if definition.name in definitions:
            raise ParseError(definition.line, definition.name, "a fresh definition name")
        definitions[definition.name] = definition.body.removeprefix(definition.parameter)

    def term(value: str, line: int) -> str:
        head, sep, rest = value.partition(" + ")
        if " " not in head:
            return value
        function, argument = head.split()
        if function not in definitions:
            raise ParseError(line, function, "a previously defined real function")
        return argument + definitions[function] + sep + rest

    def relation(rel: Relation, line: int) -> Relation:
        return Relation(term(rel.left, line), rel.op, term(rel.right, line))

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
                        (name, relation(rel, line))
                        for (name, rel), line in zip(claim.assumptions, claim.assumption_lines)
                    ),
                    goal=relation(claim.goal, claim.goal_line),
                ),
                actions=tuple(replace(a, term=term(a.term, a.line)) for a in theorem.actions),
                steps=tuple(replace(s, goal=relation(s.goal, s.line)) for s in theorem.steps),
            )
        )
    return replace(doc, theorems=tuple(expanded))
