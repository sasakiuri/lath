"""Small, ordered representation shared by the Lath and Lean front ends."""

from dataclasses import dataclass, field


class ParseError(ValueError):
    def __init__(self, line: int, text: str, expected: str):
        self.line, self.text, self.expected = line, text, expected
        self.parsed_claim: Claim | None = None
        super().__init__(f"line {line}: expected {expected}, got {text!r}")


@dataclass(frozen=True)
class Relation:
    left: str
    op: str
    right: str

    def __str__(self) -> str:
        return f"{self.left} {self.op} {self.right}"


@dataclass(frozen=True)
class Claim:
    name: str
    variables: tuple[str, ...]
    assumptions: tuple[tuple[str, Relation], ...]
    quantifiers: tuple[tuple[str, str], ...]  # ("∀" or "∃", bound name)
    goal: Relation
    variables_line: int = field(compare=False)
    assumption_lines: tuple[int, ...] = field(compare=False)
    goal_line: int = field(compare=False)


@dataclass(frozen=True)
class Action:
    kind: str  # "take" or "choose"
    term: str
    line: int = field(compare=False)
    text: str = field(compare=False)


@dataclass(frozen=True)
class Step:
    goal: Relation
    reason: str
    line: int = field(compare=False)
    text: str = field(compare=False)


@dataclass(frozen=True)
class Theorem:
    claim: Claim
    actions: tuple[Action, ...]
    steps: tuple[Step, ...]
    line: int = field(compare=False)


Document = tuple[Theorem, ...]
