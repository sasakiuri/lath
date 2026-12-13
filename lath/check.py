"""Local proof diagnostics. Passing these checks alone never certifies a theorem."""

from hashlib import sha256

from .model import Claim, Document, Relation, Theorem


def revision(source: str) -> str:
    return sha256(source.encode()).hexdigest()


def statement(claim: Claim) -> str:
    """Read the claim back independently of Lean's theorem header syntax."""
    prefix = "".join(f"∀ {name} : ℝ, " for name in claim.variables)
    prefix += "".join(f"{rel} → " for _, rel in claim.assumptions)
    prefix += "".join(f"{q} {name} : ℝ, " for q, name in claim.quantifiers)
    return prefix + str(claim.goal)


def substitute(rel: Relation, values: dict[str, str]) -> Relation:
    def replace(term: str) -> str:
        name, sep, suffix = term.partition(" ")
        return values.get(name, name) + sep + suffix

    return Relation(replace(rel.left), rel.op, replace(rel.right))


def free_names(rel: Relation) -> set[str]:
    return {t.split()[0] for t in (rel.left, rel.right) if not t[0].isdigit()}


def resolve(
    reason: str, variables: list[str], assumptions: dict[str, Relation], earlier: dict[str, Claim]
) -> Relation | None:
    """Resolve only explicit applications, without inventing missing premises."""
    name, *args = reason.split()
    if not args:
        return assumptions.get(name)
    if name == "lt_add_one" and len(args) == 1 and args[0] in variables:
        return Relation(args[0], "<", f"{args[0]} + 1")
    helper = earlier.get(name)
    if not helper or helper.quantifiers:
        return None
    n = len(helper.variables)
    if len(args) != n + len(helper.assumptions) or not set(args[:n]) <= set(variables):
        return None
    values = dict(zip(helper.variables, args[:n]))
    for (_, required), given in zip(helper.assumptions, args[n:]):
        if assumptions.get(given) != substitute(required, values):
            return None
    return substitute(helper.goal, values)


def candidates(
    goal: Relation,
    variables: list[str],
    assumptions: dict[str, Relation],
    earlier: dict[str, Claim],
) -> list[dict]:
    """Small exact-match index. Try earlier declarations with the same local names."""
    terms = {name: "assumption" for name in assumptions}
    terms.update({f"lt_add_one {x}": "Mathlib.Algebra.Order.Monoid.NatCast" for x in variables})
    for helper in earlier.values():
        args = [*helper.variables, *(name for name, _ in helper.assumptions)]
        terms[" ".join([helper.name, *args])] = "previous declaration"
    return [
        {"reference": term, "type": str(goal), "origin": origin, "remaining": [], "verified": False}
        for term, origin in terms.items()
        if resolve(term, variables, assumptions, earlier) == goal
    ]


def analyze(doc: Document, source: str) -> dict:
    rev = revision(source)
    lines = source.split("\n")
    diagnostics, obligations, declarations = [], [], []
    earlier: dict[str, Claim] = {}
    incomplete = set()

    for theorem in doc:
        result, issues, holes = _check_theorem(theorem, earlier, incomplete, rev, lines)
        declarations.append(result)
        diagnostics.extend(issues)
        obligations.extend(holes)
        if issues:
            incomplete.add(theorem.claim.name)
        earlier[theorem.claim.name] = theorem.claim
    return {
        "revision": rev,
        "declarations": declarations,
        "diagnostics": diagnostics,
        "obligations": obligations,
    }


def _explain(code: str, expected, actual) -> str:
    if code == "proof.reason_type_mismatch":
        return (
            f"This step needs {expected}. The reason {actual['reference']} proves {actual['type']}."
        )
    if code == "proof.unknown_reason":
        return f"Cannot resolve {actual} as a proof of {expected} in this context."
    if code == "proof.hole":
        return f"The placeholder {actual} leaves {expected} unproved."
    if code == "proof.conclusion_mismatch":
        return f"The chain gives {actual}. The target is {expected}."
    if code == "scope.witness":
        return f"The witness {actual} uses a variable that is not yet in scope."
    if code == "scope.unbound":
        return f"Unbound real variables: {', '.join(actual)}."
    return f"Expected {expected}, got {actual}."


def _check_theorem(
    theorem: Theorem, earlier: dict[str, Claim], incomplete: set[str], rev: str, lines: list[str]
):
    diagnostics, obligations = [], []
    claim = theorem.claim
    variables = list(claim.variables)
    assumptions = dict(claim.assumptions)
    dependencies, steps = [], []

    def issue(code, line, expected, actual, **extra):
        location = {"line": line, "text": lines[line - 1].partition("--")[0].strip()}
        if "step" in extra:
            code_text = lines[line - 1].partition("--")[0]
            marker = ":=" if ":=" in code_text else " by "
            offset = code_text.rfind(marker) + len(marker)
            location["reasonColumn"] = len(code_text) - len(code_text[offset:].lstrip()) + 1
        diagnostics.append(
            {
                "revision": rev,
                "declaration": claim.name,
                "source": location,
                "message": _explain(code, expected, actual),
                "code": code,
                "expected": expected,
                "actual": actual,
                **extra,
            }
        )

    def check_relation(rel, scope, line):
        names = free_names(rel)
        if not names:  # Lean may default a purely numeric comparison to Nat.
            issue("type.ambiguous", line, "a real variable in the comparison", str(rel))
        elif missing := names.difference(scope):
            issue("scope.unbound", line, "bound real variables", sorted(missing))

    names = [(claim.name, theorem.line)]
    names.extend((x, claim.variables_line) for x in variables)
    names.extend((x, line) for (x, _), line in zip(claim.assumptions, claim.assumption_lines))
    names.extend((x, claim.goal_line) for _, x in claim.quantifiers)
    taken = set(earlier) | {"lt_add_one", "sorry", "admit"}
    for name, line in names:
        if name in taken:
            issue("scope.duplicate", line, "a fresh name", name)
        taken.add(name)
    for (_, rel), line in zip(claim.assumptions, claim.assumption_lines):
        check_relation(rel, variables, line)
    check_relation(claim.goal, variables + [x for _, x in claim.quantifiers], claim.goal_line)

    values = {}
    if len(theorem.actions) != len(claim.quantifiers):
        issue("proof.quantifier_count", theorem.line, len(claim.quantifiers), len(theorem.actions))
    for (q, name), action in zip(claim.quantifiers, theorem.actions):
        if q == "∀":
            if action.kind != "take" or action.term != name:
                issue("proof.quantifier", action.line, f"take {name}", action.text)
            else:
                variables.append(name)
        elif action.kind != "choose":
            issue("proof.quantifier", action.line, f"choose a witness for {name}", action.text)
        elif action.term.split()[0] not in [*variables, "0", "1"]:
            issue("scope.witness", action.line, list(variables), action.term)
        else:
            values[name] = action.term

    target = substitute(claim.goal, values)
    previous = None
    strict = False
    for index, step in enumerate(theorem.steps, 1):
        sid = f"s{index}"
        goal, reason = step.goal, step.reason
        check_relation(goal, variables, step.line)
        if previous is not None and previous != goal.left:
            issue("proof.disconnected", step.line, previous, goal.left, step=sid)
        previous = goal.right
        strict |= goal.op == "<"
        context = {
            "step": sid,
            "line": step.line,
            "goal": str(goal),
            "reason": reason,
            "variables": {x: "ℝ" for x in variables},
            "assumptions": {key: str(rel) for key, rel in assumptions.items()},
            "witnesses": values,
        }
        steps.append(context)
        if reason.startswith("?") or reason in ("sorry", "admit"):
            obligations.append({"declaration": claim.name, **context})
            issue("proof.hole", step.line, str(goal), reason, step=sid)
            continue
        ref = reason.split()[0]
        if ref in earlier:
            if ref not in dependencies:
                dependencies.append(ref)
            if ref in incomplete:
                issue("proof.incomplete_dependency", step.line, "complete lemma", ref, step=sid)
        actual = resolve(reason, variables, assumptions, earlier)
        if actual is None:
            issue("proof.unknown_reason", step.line, str(goal), reason, step=sid)
        elif actual != goal:
            issue(
                "proof.reason_type_mismatch",
                step.line,
                str(goal),
                {"reference": reason, "type": str(actual)},
                step=sid,
                suggestion={"replaceStepWith": f"{actual}  by {reason}", "verified": False},
            )

    result = Relation(theorem.steps[0].goal.left, "<" if strict else "≤", previous)
    if result != target:
        issue("proof.conclusion_mismatch", theorem.steps[-1].line, str(target), str(result))
    result = {
        "name": claim.name,
        "statement": statement(claim),
        "dependencies": dependencies,
        "steps": steps,
        "localChecksPassed": not diagnostics,
    }
    return result, diagnostics, obligations
