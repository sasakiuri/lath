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
    domain: str = "ℝ"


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
    premise: Relation | None = None
    premise_line: int | None = field(default=None, compare=False)
    by_method: bool = False
    backend: bool = field(default=False, compare=False)

    @property
    def method(self) -> str | None:
        """Distinguish a mathematical instruction from a same-named Lean proof."""
        return self.reason if self.by_method else None

    @property
    def needs_proof(self) -> bool:
        return self.by_method or self.reason == "auto"


@dataclass(frozen=True)
class Split:
    kind: str  # "cases" or "induction"
    target: str
    names: tuple[str, str]  # branch facts, or predecessor and induction hypothesis
    boundary: int  # index of the first step in the second branch
    line: int = field(compare=False)


@dataclass(frozen=True)
class Theorem:
    claim: Claim
    actions: tuple[Action, ...]
    steps: tuple[Step, ...]
    line: int = field(compare=False)
    split: Split | None = None


@dataclass(frozen=True)
class Definition:
    name: str
    parameter: str
    body: str
    line: int = field(compare=False)

    def render(self, lean: bool) -> str:
        if lean:
            return f"noncomputable def {self.name} ({self.parameter} : ℝ) : ℝ := {self.body}"
        return f"define {self.name}({self.parameter} : ℝ) = {self.body}"


@dataclass(frozen=True)
class Document:
    theorems: tuple[Theorem, ...]
    definitions: tuple[Definition, ...] = ()
    comments: tuple[tuple[int, str], ...] = field(default=(), compare=False)

    def __iter__(self):
        return iter(self.theorems)

    def __getitem__(self, index):
        return self.theorems[index]

    def __len__(self) -> int:
        return len(self.theorems)
