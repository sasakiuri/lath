"""Line-oriented Lath and the deliberately small, editable Lean subset."""

import re
from collections import deque

from .model import (
    Action,
    Claim,
    Definition,
    Document,
    ParseError,
    Relation,
    Split,
    Step,
    Theorem,
)

IMPORT = "import Mathlib.Data.Real.Basic"
ID = r"[A-Za-z][A-Za-z0-9_]*"
TERM = rf"(?:{ID}(?: +{ID})?|[01])(?: *\+ *1)*"
OP = r"(?:<=|[≤<=])"
REL = rf"({TERM}) *({OP}) *({TERM})"
REASON = (
    rf"(?:Nat\.zero_le _|Nat\.succ_le_succ +{ID}|\?{ID}|(?:Eq\.(?:symm|trans)|{ID})(?: +{ID})*)"
)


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


def _lean_header(lines):
    """Join an indented binder list and lower a direct proof to an exact step."""
    line, source = lines.popleft()
    parts = [source]
    last = line
    while ":=" not in parts[-1] and lines and lines[0][1].startswith(" "):
        last, continuation = lines.popleft()
        parts.append(continuation.strip())
    header, marker, proof = " ".join(parts).partition(":=")
    if not marker or not header.startswith(("theorem ", "lemma ")):
        raise ParseError(line, source, "a theorem or lemma with a proof")
    proof = proof.strip()
    if not proof and lines and lines[0][1].startswith(" "):
        last, proof = lines.popleft()
        proof = proof.strip()
    if proof != "by":
        if (
            proof.startswith("by ")
            and not proof.startswith("by exact ")
            and proof not in ("by sorry", "by admit")
        ):
            raise ParseError(last, proof, "by exact followed by a supported reason")
        reason = proof.removeprefix("by exact ").removeprefix("by ")
        if not re.fullmatch(REASON, reason):
            raise ParseError(last, proof, "a direct proof term or by")
        lines.appendleft((last, "  exact " + reason))
    lines.appendleft((line, header.rstrip() + " := by"))


def _exact_step(claim: Claim, actions: list[Action], line: int, text: str) -> Step:
    match = re.fullmatch(rf"  exact +({REASON})", text)
    if not match:
        raise ParseError(line, text, "exact followed by a supported reason")
    witnesses = {
        name: action.term
        for (q, name), action in zip(claim.quantifiers, actions)
        if q == "∃" and action.kind == "choose"
    }

    def instantiate(term: str) -> str:
        head, sep, suffix = term.partition(" + ")
        if " " in head and head.split()[1] in witnesses:
            raise ParseError(line, text, "an explicit calculation for a function of a witness")
        return witnesses.get(head, head) + sep + suffix

    goal = claim.goal
    target = Relation(instantiate(goal.left), goal.op, instantiate(goal.right))
    return Step(target, " ".join(match[1].split()), line, text.strip())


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

    domain = "ℝ"
    quantifiers = []
    if binder := re.match(rf"∀ *({ID}) *: *ℕ *, *", body):
        if variables or assumptions:
            raise ParseError(line, source, "one natural binder without real parameters")
        quantifiers.append(("∀", binder[1]))
        domain = "ℕ"
        body = body[binder.end() :]
    while binder := re.match(rf"([∀∃]) *({ID}) *: *ℝ *, *", body):
        if domain == "ℕ":
            raise ParseError(line, source, "one natural binder")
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
        domain,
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


def _expect(lines, pattern: str, expected: str):
    line, text = lines.popleft()
    match = re.fullmatch(pattern, text)
    if not match:
        raise ParseError(line, text, expected)
    return match


def _chain(lines, lean: bool, indent: int) -> list[Step]:
    steps = []
    previous = None
    while True:
        line, source = lines[0]
        if not source or source.startswith(("theorem ", "lemma ")):
            break
        if lean:
            if source.startswith(("  · ", "  | ")):
                break
            if not source.startswith(" " * indent) or source[indent:].startswith(" "):
                raise ParseError(line, source, f"a calc step indented by {indent} spaces")
            source = source[indent:]
        elif source == "end" or source.startswith("case "):
            break
        step = parse_step(source, previous, line, lean=lean)
        steps.append(step)
        previous = step.goal.right
        lines.popleft()
    if not steps:
        raise ParseError(line, source, "at least one calc step")
    return steps


def _branches(lines, lean: bool) -> tuple[list[Step], Split]:
    line, text = lines.popleft()
    cases = rf"  rcases lt_or_eq_of_le ({ID}) with ({ID}) \| ({ID})" if lean else rf"cases ({ID})"
    induction = rf"  induction ({ID}) with" if lean else rf"induction ({ID})"
    if match := re.fullmatch(cases, text):
        kind, target = "cases", match[1]
        if lean:
            first = match[2]
            _expect(lines, "  · calc", "the strict branch")
        else:
            first = _expect(lines, rf"case lt ({ID})", "case lt <name>")[1]
            _expect(lines, "calc", "calc")
        left = _chain(lines, lean, 6)
        if lean:
            second = match[3]
            _expect(lines, "  · calc", "the equality branch")
        else:
            second = _expect(lines, rf"case eq ({ID})", "case eq <name>")[1]
            _expect(lines, "calc", "calc")
    elif match := re.fullmatch(induction, text):
        kind, target = "induction", match[1]
        _expect(lines, r"  \| zero =>" if lean else "case zero", "the zero case")
        _expect(lines, "    calc" if lean else "calc", "calc")
        left = _chain(lines, lean, 6)
        pattern = rf"  \| succ ({ID}) ({ID}) =>" if lean else rf"case succ ({ID}) ({ID})"
        first, second = _expect(lines, pattern, "the successor case").groups()
        _expect(lines, "    calc" if lean else "calc", "calc")
    else:
        raise ParseError(line, text, "calc, cases or induction")
    right = _chain(lines, lean, 6)
    return left + right, Split(kind, target, (first, second), len(left), line)


def parse(text: str, *, lean: bool = False) -> Document:
    """Consume every nonblank line. Unsupported Lean commands are errors."""
    lines = deque()
    comments = []
    raw = text.split("\n")
    for line, source in enumerate(raw, 1):
        if re.search(r"\r(?!$)|[\v\f\x1c-\x1e\x85\u2028\u2029]", source) or (
            line == len(raw) and source.endswith("\r")
        ):
            raise ParseError(line, source, "LF or CRLF line endings")
        code, marker, comment = source.partition("--")
        if marker:
            comments.append((line, marker + comment.rstrip("\r")))
        code = code.rstrip() if lean else code.strip()
        if code:
            lines.append((line, code))
    lines.append((len(raw) + int(bool(raw[-1])), ""))  # EOF

    def expect(expected: str) -> None:
        _expect(lines, re.escape(expected), expected)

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
        if lean:
            _lean_header(lines)
        claim = _claim(lines, lean)
        try:
            if not lean:
                expect("proof")
            actions = []
            while True:
                line, source = lines[0]
                if match := re.fullmatch(indent + take, source):
                    actions.append(Action("take", match[1], line, source.strip()))
                elif match := re.fullmatch(indent + choose, source):
                    actions.append(Action("choose", _term(match[1]), line, source.strip()))
                else:
                    break
                lines.popleft()
            split = None
            if lean and lines[0][1].startswith("  exact "):
                steps = [_exact_step(claim, actions, *lines.popleft())]
            elif lines[0][1] == indent + "calc":
                lines.popleft()
                steps = _chain(lines, lean, 4)
            else:
                steps, split = _branches(lines, lean)
            if not lean:
                expect("end")
        except ParseError as error:
            error.parsed_claim = claim
            raise
        declarations.append(Theorem(claim, tuple(actions), tuple(steps), start, split))
    return Document(tuple(declarations), tuple(definitions), tuple(comments))


def _goal(claim: Claim) -> str:
    return "".join(f"{q} {name} : {claim.domain}, " for q, name in claim.quantifiers) + str(
        claim.goal
    )


def lean_header(claim: Claim) -> str:
    variables = f" ({' '.join(claim.variables)} : {claim.domain})" if claim.variables else ""
    hypotheses = "".join(f" ({name} : {rel})" for name, rel in claim.assumptions)
    return f"theorem {claim.name}{variables}{hypotheses} : {_goal(claim)} := by"


def _comments_before(comments, line: int, indent=0):
    while comments and comments[0][0] <= line:
        yield " " * indent + comments.popleft()[1]


def _render_theorem(theorem: Theorem, lean: bool, comments) -> str:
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
        lines.extend(_comments_before(comments, action.line, 2))
        if not lean:
            lines.append(f"  {action.kind} {action.term}")
        elif action.kind == "take":
            lines.append(f"  intro {action.term}")
        else:
            lines.append(f"  refine ⟨{action.term}, ?_⟩")

    def chain(steps, indent: int):
        previous = None
        for step in steps:
            lines.extend(_comments_before(comments, step.line, indent))
            goal = step.goal
            left = goal.left
            if previous == left:
                left = "_" if lean else " " * len(steps[0].goal.left)
            marker = " := " if lean else "  by "
            lines.append(" " * indent + f"{left} {goal.op} {goal.right}{marker}{step.reason}")
            previous = goal.right

    split = theorem.split
    if split is None:
        lines.append("  calc")
        chain(theorem.steps, 4)
    else:
        first, second = split.names
        if split.kind == "cases":
            if lean:
                lines.append(f"  rcases lt_or_eq_of_le {split.target} with {first} | {second}")
                headers = (["  · calc"], ["  · calc"])
            else:
                lines.append(f"  cases {split.target}")
                headers = ([f"  case lt {first}", "    calc"], [f"  case eq {second}", "    calc"])
        else:
            lines.append(f"  induction {split.target}" + (" with" if lean else ""))
            zero = "  | zero =>" if lean else "  case zero"
            successor = f"  | succ {first} {second} =>" if lean else f"  case succ {first} {second}"
            headers = ([zero, "    calc"], [successor, "    calc"])
        lines.extend(headers[0])
        chain(theorem.steps[: split.boundary], 6)
        lines.extend(headers[1])
        chain(theorem.steps[split.boundary :], 6)
    if not lean:
        lines.append("end")
    return "\n".join(lines)


def render(doc: Document, *, lean: bool = False) -> str:
    sections = [IMPORT] if lean else []
    comments = deque(doc.comments)
    for definition in doc.definitions:
        sections.append(
            "\n".join([*_comments_before(comments, definition.line), definition.render(lean)])
        )
    for theorem in doc:
        prefix = list(_comments_before(comments, theorem.line))
        sections.append("\n".join([*prefix, _render_theorem(theorem, lean, comments)]))
    if comments:
        sections.append("\n".join(text for _, text in comments))
    return "\n\n".join(sections) + "\n"
