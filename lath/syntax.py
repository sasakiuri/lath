"""Line-oriented Lath and the deliberately small, editable Lean subset."""

import re
from collections import deque

from .model import Action, Claim, Definition, Document, ParseError, Relation, Step, Theorem

IMPORT = "import Mathlib.Data.Real.Basic"
ID = r"[A-Za-z][A-Za-z0-9_]*"
TERM = rf"(?:{ID}(?: +{ID})?|[01])(?: *\+ *1)*"
OP = r"(?:<=|[≤<=])"
REL = rf"({TERM}) *({OP}) *({TERM})"
REASON = rf"(?:\?{ID}|(?:Eq\.(?:symm|trans)|{ID})(?: +{ID})*)"


def _term(text: str) -> str:
    return " ".join(text.replace("+", " + ").split())


def _relation(text: str, line: int, source: str) -> Relation:
    match = re.fullmatch(REL, text)
    if not match:
        raise ParseError(line, source, "a relation between real terms")
    left, op, right = match.groups()
    return Relation(_term(left), "≤" if op == "<=" else op, _term(right))


def parse_step(text: str, previous: str | None, line: int, *, lean: bool = False) -> Step:
    """Resolve the single permitted elision against the preceding right side."""
    if not lean:
        text = text.strip(" \t")
    lhs = rf"({TERM}|_)" if lean else rf"({TERM})?"
    marker = r":=(?: +by +exact)?" if lean else "by"
    match = re.fullmatch(rf"{lhs} *({OP}) *({TERM}) +{marker} +({REASON})", text)
    if not match:
        raise ParseError(line, text, f"a relation followed by '{marker}' and a reason")
    left, op, right, reason = match.groups()
    if left in (None, "_"):
        if previous is None:
            raise ParseError(line, text, "an explicit first left side")
        left = previous
    return Step(
        Relation(_term(left), "≤" if op == "<=" else op, _term(right)),
        " ".join(reason.split()),
        line,
        text,
    )


def _claim(lines: deque[tuple[int, str]], lean: bool) -> Claim:
    line, source = lines.popleft()
    header = rf"(?:theorem|lemma) +({ID})" + (
        r"((?: +\([^()]+\))*) *: *(.+) +:= by" if lean else ""
    )
    match = re.fullmatch(header, source)
    if not match:
        raise ParseError(line, source, "a theorem header")
    name = match[1]
    variables: tuple[str, ...] = ()
    assumptions = []
    variables_line = line
    assumption_lines = []
    if lean:
        for binder in re.findall(r"\(([^()]+)\)", match[2]):
            real_names = re.fullmatch(rf"({ID}(?: +{ID})*) *: *ℝ", binder)
            if real_names and not assumptions:
                variables += tuple(real_names[1].split())
            else:
                assumptions.append(_assumption(binder, line, source))
                assumption_lines.append(line)
        body = match[3].rstrip()
    else:
        if lines[0][1].startswith("let "):
            line, source = lines.popleft()
            variables_line = line
            names = re.fullmatch(rf"let +({ID}(?: *, *{ID})*) *∈ *ℝ", source)
            if not names:
                raise ParseError(line, source, "let a, b ∈ ℝ")
            variables = tuple(re.split(r" *, *", names[1]))
        while lines[0][1].startswith("assume "):
            line, source = lines.popleft()
            assumptions.append(_assumption(source.removeprefix("assume ").lstrip(), line, source))
            assumption_lines.append(line)
        line, source = lines.popleft()
        if not source.startswith("show "):
            raise ParseError(line, source, "show followed by a proposition")
        body = source.removeprefix("show ").lstrip()

    quantifiers = []
    while binder := re.match(rf"([∀∃]) *({ID}) *: *ℝ *, *", body):
        quantifiers.append(binder.groups())
        body = body[binder.end() :]
    goal = _relation(body, line, source)
    return Claim(
        name,
        variables,
        tuple(assumptions),
        tuple(quantifiers),
        goal,
        variables_line,
        tuple(assumption_lines),
        line,
    )


def _assumption(text: str, line: int, source: str) -> tuple[str, Relation]:
    match = re.fullmatch(rf"({ID}) *: *(.+)", text)
    if not match:
        raise ParseError(line, source, "a named assumption")
    return match[1], _relation(match[2], line, source)


def _definition(line: int, text: str, lean: bool) -> Definition:
    prefix = "noncomputable +def" if lean else "define"
    marker = r": *ℝ *:=" if lean else "="
    match = re.fullmatch(
        rf"{prefix} +({ID}) *\( *({ID}) *: *ℝ *\) *{marker} *(\2(?: *\+ *1)*)", text
    )
    if not match:
        raise ParseError(line, text, "a real unary definition with body x or x + 1 + …")
    name, parameter, body = match.groups()
    return Definition(name, parameter, _term(body), line)


def parse(text: str, *, lean: bool = False) -> Document:
    """Consume every nonblank line. Unsupported Lean commands are errors."""
    lines = deque()
    raw = text.split("\n")
    for line, source in enumerate(raw, 1):
        if re.search(r"\r(?!$)|[\v\f\x1c-\x1e\x85\u2028\u2029]", source) or (
            line == len(raw) and source.endswith("\r")
        ):
            raise ParseError(line, source, "LF or CRLF line endings")
        code = source.rstrip() if lean else source.partition("--")[0].strip()
        if code:
            lines.append((line, code))
    lines.append((len(raw) + int(bool(raw[-1])), ""))  # EOF

    def expect(expected: str) -> None:
        line, source = lines.popleft()
        if source != expected:
            raise ParseError(line, source, expected)

    if lean:
        expect(IMPORT)
    indent = "  " if lean else ""
    take = rf"intro +({ID})" if lean else rf"take +({ID})"
    choose = rf"refine ⟨({TERM}), *\?_⟩" if lean else rf"choose +({TERM})"
    definitions = []
    while lines[0][1].startswith("noncomputable " if lean else "define "):
        definitions.append(_definition(*lines.popleft(), lean))
    declarations = []
    while lines[0][1] or not (declarations or definitions):
        start = lines[0][0]
        claim = _claim(lines, lean)
        try:
            if not lean:
                expect("proof")
            actions = []
            while lines[0][1] != indent + "calc":
                line, source = lines.popleft()
                if match := re.fullmatch(indent + take, source):
                    actions.append(Action("take", match[1], line, source.strip()))
                elif match := re.fullmatch(indent + choose, source):
                    actions.append(Action("choose", _term(match[1]), line, source.strip()))
                else:
                    raise ParseError(line, source, "a quantifier step or calc")
            expect(indent + "calc")
            steps = []
            previous = None
            while True:
                line, source = lines[0]
                if lean and (not source or source.startswith(("theorem ", "lemma "))):
                    break
                if not lean and (
                    not source or source == "end" or source.startswith(("theorem ", "lemma "))
                ):
                    break
                if lean and (not source.startswith("    ") or source[4:].startswith(" ")):
                    raise ParseError(line, source, "a calc step indented by four spaces")
                step = parse_step(source[4:] if lean else source, previous, line, lean=lean)
                steps.append(step)
                previous = step.goal.right
                lines.popleft()
            if not steps:
                raise ParseError(line, source, "at least one calc step")
            if not lean:
                expect("end")
        except ParseError as error:
            error.parsed_claim = claim
            raise
        declarations.append(Theorem(claim, tuple(actions), tuple(steps), start))
    return Document(tuple(declarations), tuple(definitions))


def _goal(claim: Claim) -> str:
    return "".join(f"{q} {name} : ℝ, " for q, name in claim.quantifiers) + str(claim.goal)


def lean_header(claim: Claim) -> str:
    variables = f" ({' '.join(claim.variables)} : ℝ)" if claim.variables else ""
    hypotheses = "".join(f" ({name} : {rel})" for name, rel in claim.assumptions)
    return f"theorem {claim.name}{variables}{hypotheses} : {_goal(claim)} := by"


def _render_theorem(theorem: Theorem, lean: bool) -> str:
    claim = theorem.claim
    if lean:
        lines = [lean_header(claim)]
    else:
        lines = [f"theorem {claim.name}"]
        if claim.variables:
            lines.append(f"  let {', '.join(claim.variables)} ∈ ℝ")
        lines.extend(f"  assume {name} : {rel}" for name, rel in claim.assumptions)
        lines.extend([f"  show {_goal(claim)}", "proof"])
    for action in theorem.actions:
        if not lean:
            lines.append(f"  {action.kind} {action.term}")
        elif action.kind == "take":
            lines.append(f"  intro {action.term}")
        else:
            lines.append(f"  refine ⟨{action.term}, ?_⟩")
    lines.append("  calc")
    previous = None
    for step in theorem.steps:
        goal = step.goal
        left = goal.left
        if previous == left:
            left = "_" if lean else " " * len(theorem.steps[0].goal.left)
        marker = " := " if lean else "  by "
        lines.append(f"    {left} {goal.op} {goal.right}{marker}{step.reason}")
        previous = goal.right
    if not lean:
        lines.append("end")
    return "\n".join(lines)


def render(doc: Document, *, lean: bool = False) -> str:
    sections = [IMPORT] if lean else []
    sections.extend(definition.render(lean) for definition in doc.definitions)
    sections.extend(_render_theorem(thm, lean) for thm in doc)
    return "\n\n".join(sections) + "\n"
