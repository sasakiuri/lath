"""Line-oriented Lath and the deliberately small, editable Lean subset."""

import re
from collections import deque
from dataclasses import replace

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
from .rules import DEFAULT_BUDGET, substitute
from .terms import expr
from .vocabulary import METHODS

IMPORT = "import Mathlib.Data.Real.Basic"
ID = r"[A-Za-z][A-Za-z0-9_]*"
TERM = r"[A-Za-z0-9_()+*×·^↑:ℝℕ \t]+"
OP = r"(?:<=|[≤<=])"
REL = rf"({TERM})({OP})({TERM})"
_CALCULATION_HEADER = "calculation|calc"
_QUALIFIED = {
    "Nat.zero_le",
    "Nat.succ_le_succ",
    "Nat.cast_lt.mp",
    "Nat.cast_lt.mpr",
    "Nat.cast_le.mp",
    "Nat.cast_le.mpr",
    "Nat.cast_inj.mp",
    "Nat.cast_inj.mpr",
    "Eq.symm",
    "Eq.trans",
    "Add.add",
    "Mul.mul",
    "HPow.hPow",
}
_CONTROL = {
    "auto",
    "by",
    "sorry",
    "admit",
    "exact",
    "let",
    "fun",
    "match",
    "do",
    "if",
    "show",
    "have",
}


def _lean_notation(code: str, line: int) -> None:
    # In Lean these glyphs have other meanings. A branch bullet is structural.
    if "×" in code or ("·" in code and code != "  · calc"):
        raise ParseError(line, code, "'*' for multiplication in Lean")


def _reason(text: str, line: int, source: str, *, lean: bool) -> str:
    """Only applications and placeholders, never embedded tactics or commands."""
    reason = " ".join(text.split())
    if reason in {"sorry", "admit"} or re.fullmatch(rf"\?{ID}", reason):
        return reason
    if not lean and reason in {"automatic reasoning", "auto"}:
        return "auto"
    if not lean:
        reason = reason.replace("×", "*").replace("·", "*")
    head = reason.partition(" ")[0]

    def reference(token):
        if token in _QUALIFIED or re.fullmatch(ID, token):
            return True
        # Preserve qualified constants in the supported Lean term grammar.
        # Only the checker can resolve them. No tactics or commands are run.
        return (
            lean
            and re.fullmatch(rf"{ID}(?:\.{ID})+", token)
            and not (set(token.split(".")) & _CONTROL)
        )

    if not reference(head):
        raise ParseError(line, source, "a proof reference")
    depth = 0
    for token in re.findall(rf"{ID}(?:\.{ID})*|[0-9]+|[^ ]", reason):
        if token in _CONTROL or not (
            reference(token)
            or re.fullmatch(r"[0-9]+", token)
            or token in {"_", "(", ")", "+", "*", "^"}
        ):
            raise ParseError(line, source, "an explicit proof term")
        depth += (token == "(") - (token == ")")
        if not 0 <= depth <= 64:
            raise ParseError(line, source, "balanced proof arguments of depth at most 64")
    if depth:
        raise ParseError(line, source, "a closed proof argument")
    return reason


def _term(text: str, line: int) -> str:
    try:
        return str(expr(text))
    except ValueError as error:
        raise ParseError(line, text, str(error)) from error


def _relation(text: str, line: int, source: str) -> Relation:
    match = re.fullmatch(REL, text)
    if not match:
        raise ParseError(line, source, "a relation between terms")
    left, op, right = match.groups()
    return Relation(_term(left, line), "≤" if op == "<=" else op, _term(right, line))


def _witnesses(claim: Claim, actions) -> dict[str, str]:
    return {
        name: action.term
        for (q, name), action in zip(claim.quantifiers, actions)
        if q == "∃" and action.kind == "choose"
    }


def _instantiate_step(step: Step, witnesses: dict[str, str]) -> Step:
    """Expand witness names in terms and explicit argument positions."""
    if step.by_method:
        return replace(step, goal=_instantiate(step.goal, witnesses, step.line))
    head, space, args = step.reason.partition(" ")

    def argument(token):
        value = witnesses.get(token[0], token[0])
        return f"({value})" if " " in value else value

    args = re.sub(rf"(?<![A-Za-z0-9_.]){ID}(?![A-Za-z0-9_.])", argument, args)
    return replace(
        step, goal=_instantiate(step.goal, witnesses, step.line), reason=head + space + args
    )


def _instantiate(rel: Relation, witnesses: dict[str, str], line: int) -> Relation:
    try:
        return substitute(rel, witnesses)
    except ValueError as error:
        raise ParseError(line, str(rel), str(error)) from error


def parse_step(text: str, previous: str | None, line: int, *, lean: bool = False) -> Step:
    """The previous right endpoint supplies an omitted left endpoint."""
    if text.splitlines() != [text]:
        raise ParseError(line, text, "one calculation step")
    if lean:
        _lean_notation(text, line)
    else:
        text = text.strip(" \t")
    marker = r" :=(?: +by +exact)? +" if lean else r" by +"
    parts = re.split(marker, text, maxsplit=1)
    if len(parts) != 2:
        raise ParseError(line, text, "a relation followed by a reason")
    body, reason = parts
    if (lean and re.match(rf"_ *{OP}", body)) or (not lean and re.match(OP, body)):
        if previous is None:
            raise ParseError(line, text, "an explicit first left side")
        body = previous + " " + (body[1:] if lean else body)
    goal = _relation(body, line, text)
    reason = " ".join(reason.split())
    if lean and reason in ("by sorry", "by admit", "by rfl"):
        reason = reason[3:]
    return _proof_step(goal, reason, line, text, lean=lean)


def _proof_step(goal: Relation, reason: str, line: int, text: str, *, lean: bool) -> Step:
    if not lean and reason in METHODS:
        return Step(goal, reason, line, text, by_method=True)
    backend = not lean and reason.startswith("Lean ")
    if backend:
        reason = reason.removeprefix("Lean ")
        if reason in {"sorry", "admit"} or reason.startswith("?"):
            raise ParseError(line, text, "an explicit Lean proof application")
    term = _reason(reason, line, text, lean=lean or backend)
    return Step(goal, term, line, text, backend=backend)


def _conclusion(lines, claim: Claim, actions: list[Action]) -> Step:
    """Lower mathematical prose to one goal, optionally with a required premise."""
    witnesses = _witnesses(claim, actions)

    def read(line, text):
        return _instantiate(_relation(text, line, text), witnesses, line)

    line, text = lines.popleft()
    head, _, body = text.partition(" ")
    if head != "since":
        return Step(read(line, body), "auto", line, text)
    premise = read(line, body)
    step_line, step = lines.popleft()
    goal = read(step_line, step)
    end_line, end = lines.popleft()
    if not end.startswith("therefore ") or read(end_line, end[10:]) != goal:
        raise ParseError(end_line, end, f"therefore {goal} after witness substitution")
    return Step(goal, "auto", step_line, step, premise, line)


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
            and proof not in ("by sorry", "by admit", "by rfl")
        ):
            raise ParseError(last, proof, "by exact followed by a supported reason")
        reason = (
            proof[3:]
            if proof in ("by sorry", "by admit", "by rfl")
            else proof.removeprefix("by exact ")
        )
        lines.appendleft((last, "  exact " + reason))
    lines.appendleft((line, header.rstrip() + " := by"))


def _exact_step(claim: Claim, actions: list[Action], line: int, text: str) -> Step:
    reason = _reason(text.removeprefix("  exact "), line, text, lean=True)
    target = _instantiate(claim.goal, _witnesses(claim, actions), line)
    return Step(target, reason, line, text.strip())


def _claim(lines: deque[tuple[int, str]], lean: bool) -> Claim:
    line, source = lines.popleft()
    match = re.fullmatch(rf"(?:theorem|lemma) +({ID})(.*)", source)
    if not match or (not lean and match[2]):
        raise ParseError(line, source, "a theorem header")
    name = match[1]
    domain = "ℝ"
    variables: tuple[str, ...] = ()
    assumptions = []
    variables_line = line
    assumption_lines = []
    if lean:
        # Parenthesized subexpressions inside hypothesis types must stay intact.
        rest = match[2].strip()
        while rest.startswith("("):
            depth = 0
            for pos, char in enumerate(rest):
                depth += (char == "(") - (char == ")")
                if depth == 0:
                    break
            if depth:
                raise ParseError(line, source, "a closed parameter binder")
            binder, rest = rest[1:pos], rest[pos + 1 :].lstrip()
            names = re.fullmatch(rf"({ID}(?: +{ID})*) *: *([ℝℕ])", binder)
            if names and not assumptions:
                if variables and names[2] != domain:
                    raise ParseError(line, source, "a single domain for all variables")
                domain = names[2]
                variables += tuple(names[1].split())
            else:
                assumptions.append(_assumption(binder, line, source))
                assumption_lines.append(line)
        if not rest.startswith(":") or not rest.endswith(" := by"):
            raise ParseError(line, source, "a theorem type")
        body = rest[1:].removesuffix(" := by").strip()
    else:
        if lines[0][1].startswith("let "):
            line, source = lines.popleft()
            variables_line = line
            names = re.fullmatch(rf"let +({ID}(?: *, *{ID})*) *∈ *([ℝℕ])", source)
            if not names:
                raise ParseError(line, source, "let a, b ∈ ℝ or let a, b ∈ ℕ")
            variables = tuple(re.split(r" *, *", names[1]))
            domain = names[2]
        while lines[0][1].startswith("assume "):
            line, source = lines.popleft()
            assumptions.append(_assumption(source.removeprefix("assume ").lstrip(), line, source))
            assumption_lines.append(line)
        line, source = lines.popleft()
        if not source.startswith("show "):
            raise ParseError(line, source, "show followed by a proposition")
        body = source.removeprefix("show ").lstrip()

    annotation = ":" if lean else "[:∈]"
    quantifiers = []
    if binder := re.match(rf"∀ *({ID}) *{annotation} *ℕ *, *", body):
        if variables or assumptions:
            raise ParseError(line, source, "one natural binder without parameters")
        quantifiers.append(("∀", binder[1]))
        domain = "ℕ"
        body = body[binder.end() :]
    while binder := re.match(rf"([∀∃]) *({ID}) *{annotation} *ℝ *, *", body):
        if domain == "ℕ":
            raise ParseError(line, source, "one natural binder")
        quantifiers.append(binder.groups())
        body = body[binder.end() :]
    # A closed induction base has no binder from which to recover its type.
    typed = re.fullmatch(rf"\(({TERM}): *ℕ *\) *({OP})({TERM})", body)
    if typed and not (variables or assumptions or quantifiers):
        domain = "ℕ"
        body = "".join(typed.groups())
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
    match = re.fullmatch(rf"{prefix} +({ID}) *\( *({ID}) *: *ℝ *\) *{marker} *({TERM})", text)
    if not match:
        raise ParseError(line, text, "a unary real definition")
    name, parameter, body = match.groups()
    return Definition(name, parameter, _term(body, line), line)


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
        raise ParseError(line, source, "at least one calculation step")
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
            first = _expect(
                lines, rf"case +(?:strict +inequality|lt) +({ID})", "case strict inequality <name>"
            )[1]
            _expect(lines, _CALCULATION_HEADER, "calculation")
        left = _chain(lines, lean, 6)
        if lean:
            second = match[3]
            _expect(lines, "  · calc", "the equality branch")
        else:
            second = _expect(lines, rf"case +(?:equality|eq) +({ID})", "case equality <name>")[1]
            _expect(lines, _CALCULATION_HEADER, "calculation")
    elif match := re.fullmatch(induction, text):
        kind, target = "induction", match[1]
        _expect(lines, r"  \| zero =>" if lean else "case zero", "the zero case")
        header = "    calc" if lean else _CALCULATION_HEADER
        _expect(lines, header, "calc" if lean else "calculation")
        left = _chain(lines, lean, 6)
        pattern = (
            rf"  \| succ ({ID}) ({ID}) =>" if lean else rf"case +(?:successor|succ) +({ID}) +({ID})"
        )
        expected = "the successor case" if lean else "case successor <predecessor> <hypothesis>"
        first, second = _expect(lines, pattern, expected).groups()
        _expect(lines, header, "calc" if lean else "calculation")
    else:
        expected = "calc, rcases or induction" if lean else "calculation, cases or induction"
        raise ParseError(line, text, expected)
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
            if lean:
                _lean_notation(code, line)
            lines.append((line, code))
    lines.append((len(raw) + int(bool(raw[-1])), ""))  # EOF

    def expect(expected: str) -> None:
        _expect(lines, re.escape(expected), expected)

    if lean:
        expect(IMPORT)
    indent = "  " if lean else ""
    take = rf"intro +({ID})" if lean else rf"take +({ID})"
    choose = rf"refine ⟨({TERM}), *\?_⟩" if lean else rf"choose +(?:({ID}) *= *)?({TERM})"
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
                    if not lean and match[1]:
                        index = len(actions)
                        if index >= len(claim.quantifiers) or claim.quantifiers[index] != (
                            "∃",
                            match[1],
                        ):
                            raise ParseError(line, source, "the next existential binder")
                    term = _term(match[1] if lean else match[2], line)
                    if not lean:
                        witnesses = _witnesses(claim, actions)
                        # Named witnesses are abbreviations, never new hypotheses.
                        if witnesses:
                            try:
                                term = str(
                                    expr(term).subst({k: expr(v) for k, v in witnesses.items()})
                                )
                            except ValueError as error:
                                raise ParseError(line, source, str(error)) from error
                    actions.append(Action("choose", term, line, source.strip()))
                else:
                    break
                lines.popleft()
            split = None
            if not lean and lines[0][1].startswith(
                ("clearly ", "obviously ", "therefore ", "since ")
            ):
                steps = [_conclusion(lines, claim, actions)]
            elif not lean and lines[0][1].startswith("by "):
                line, text = lines.popleft()
                step = _proof_step(claim.goal, " ".join(text[3:].split()), line, text, lean=False)
                steps = [_instantiate_step(step, _witnesses(claim, actions))]
            elif lean and (lines[0][1].startswith("  exact ") or lines[0][1] == "  rfl"):
                steps = [_exact_step(claim, actions, *lines.popleft())]
            elif re.fullmatch("  calc" if lean else _CALCULATION_HEADER, lines[0][1]):
                lines.popleft()
                steps = _chain(lines, lean, 4)
                if not lean and (witnesses := _witnesses(claim, actions)):
                    steps = [_instantiate_step(step, witnesses) for step in steps]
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
    if claim.domain == "ℕ" and not (claim.variables or claim.assumptions or claim.quantifiers):
        return f"({claim.goal.left} : ℕ) {claim.goal.op} {claim.goal.right}"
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


def _render_theorem(theorem: Theorem, lean: bool, comments, earlier: set[str]) -> str:
    claim = theorem.claim
    if lean:
        lines = [lean_header(claim)]
    else:
        lines = [f"theorem {claim.name}"]
        if claim.variables:
            lines.append(f"  let {', '.join(claim.variables)} ∈ {claim.domain}")
        lines.extend(f"  assume {name} : {rel}" for name, rel in claim.assumptions)
        lines.extend([f"  show {_goal(claim)}", "proof"])
    split = theorem.split
    shortcut = (
        not lean and split is None and len(theorem.steps) == 1 and theorem.steps[0].reason == "auto"
    )
    for index, action in enumerate(theorem.actions):
        lines.extend(_comments_before(comments, action.line, 2))
        if (
            shortcut
            and action.kind == "choose"
            and index < len(claim.quantifiers)
            and claim.quantifiers[index][0] == "∃"
        ):
            lines.append(f"  choose {claim.quantifiers[index][1]} = {action.term}")
        elif not lean:
            lines.append(f"  {action.kind} {action.term}")
        elif action.kind == "take":
            lines.append(f"  intro {action.term}")
        else:
            lines.append(f"  refine ⟨{action.term}, ?_⟩")

    local = {name for name, _ in claim.assumptions}
    if split:
        local.update(split.names if split.kind == "cases" else split.names[1:])

    def wording(step):
        reason = step.reason
        if lean or step.by_method or reason.startswith("?") or reason in {"sorry", "admit"}:
            return reason
        if reason == "auto":
            return "automatic reasoning"
        # A local reference may itself be named 'symmetry'. Escape it so a
        # subsequent parse cannot reinterpret that reference as a method.
        head = reason.partition(" ")[0]
        if (
            not step.backend
            and (reason in local or head in earlier)
            and (reason not in METHODS and reason != "automatic reasoning" and head != "Lean")
        ):
            return reason
        return f"Lean {reason}"

    def chain(steps, indent: int):
        previous = None
        for step in steps:
            lines.extend(_comments_before(comments, step.line, indent))
            goal = step.goal
            left = goal.left
            if previous == left:
                left = "_" if lean else " " * len(steps[0].goal.left)
            marker = " := " if lean else "  by "
            lines.append(" " * indent + f"{left} {goal.op} {goal.right}{marker}{wording(step)}")
            previous = goal.right

    if shortcut:
        step = theorem.steps[0]
        target = _instantiate(claim.goal, _witnesses(claim, theorem.actions), step.line)
        # Keep a mismatched step visible rather than changing the proof on output.
        conclusion = claim.goal if target == step.goal else step.goal
        if step.premise:
            lines.extend(_comments_before(comments, step.premise_line or step.line, 2))
            lines.append(f"  since {step.premise}")
            lines.extend(_comments_before(comments, step.line, 4))
            lines.extend([f"    {step.goal}", f"  therefore {conclusion}"])
        elif target == step.goal:
            lines.extend(_comments_before(comments, step.line, 2))
            lines.append(f"  clearly {conclusion}")
        else:
            lines.append("  calculation")
            chain(theorem.steps, 4)
    elif split is None:
        lines.append("  calc" if lean else "  calculation")
        chain(theorem.steps, 4)
    else:
        first, second = split.names
        if split.kind == "cases":
            if lean:
                lines.append(f"  rcases lt_or_eq_of_le {split.target} with {first} | {second}")
                headers = (["  · calc"], ["  · calc"])
            else:
                lines.append(f"  cases {split.target}")
                headers = (
                    [f"  case strict inequality {first}", "    calculation"],
                    [f"  case equality {second}", "    calculation"],
                )
        else:
            lines.append(f"  induction {split.target}" + (" with" if lean else ""))
            zero = "  | zero =>" if lean else "  case zero"
            successor = (
                f"  | succ {first} {second} =>" if lean else f"  case successor {first} {second}"
            )
            header = "    calc" if lean else "    calculation"
            headers = ([zero, header], [successor, header])
        lines.extend(headers[0])
        chain(theorem.steps[: split.boundary], 6)
        lines.extend(headers[1])
        chain(theorem.steps[split.boundary :], 6)
    if not lean:
        lines.append("end")
    return "\n".join(lines)


def render(
    doc: Document, *, lean: bool = False, budget: int = DEFAULT_BUDGET, explicit: bool = False
) -> str:
    if lean and any(step.needs_proof for theorem in doc for step in theorem.steps):
        from .check import materialize

        doc = materialize(doc, budget=budget)
    elif not lean and not explicit:
        from .check import naturalize

        doc = naturalize(doc, budget=budget)
    sections = [IMPORT] if lean else []
    comments = deque(doc.comments)
    for definition in doc.definitions:
        sections.append(
            "\n".join([*_comments_before(comments, definition.line), definition.render(lean)])
        )
    earlier = set()
    for theorem in doc:
        prefix = list(_comments_before(comments, theorem.line))
        sections.append("\n".join([*prefix, _render_theorem(theorem, lean, comments, earlier)]))
        earlier.add(theorem.claim.name)
    if comments:
        sections.append("\n".join(text for _, text in comments))
    return "\n\n".join(sections) + "\n"
