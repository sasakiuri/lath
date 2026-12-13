"""Local proof diagnostics. Passing these checks alone never certifies a theorem."""

from dataclasses import dataclass, replace
from hashlib import sha256

from .definitions import unfold
from .model import Claim, Document, ParseError, Relation, Theorem


def revision(source: str) -> str:
    return sha256(source.encode()).hexdigest()


def statement(claim: Claim) -> str:
    """Read the claim back independently of Lean's theorem header syntax."""
    prefix = "".join(f"∀ {name} : {claim.domain}, " for name in claim.variables)
    prefix += "".join(f"{rel} → " for _, rel in claim.assumptions)
    prefix += "".join(f"{q} {name} : {claim.domain}, " for q, name in claim.quantifiers)
    return prefix + str(claim.goal)


def substitute(rel: Relation, values: dict[str, str]) -> Relation:
    def replace(term: str) -> str:
        name, sep, suffix = term.partition(" ")
        return values.get(name, name) + sep + suffix

    return Relation(replace(rel.left), rel.op, replace(rel.right))


def free_names(rel: Relation) -> set[str]:
    return {t.split()[0] for t in (rel.left, rel.right) if not t[0].isdigit()}


@dataclass(frozen=True)
class Rule:
    """The real specialization of a lemma. Only parameters are explicit terms."""

    parameters: tuple[str, ...]
    premises: tuple[Relation, ...]
    conclusion: Relation
    origin: str


_ORDER = "Mathlib.Order.Defs.PartialOrder"


def _transitive(first: str, second: str, result: str, origin: str = _ORDER) -> Rule:
    return Rule(
        (),
        (Relation("a", first, "b"), Relation("b", second, "c")),
        Relation("a", result, "c"),
        origin,
    )


_RULES = {
    "lt_add_one": Rule(
        ("a",), (), Relation("a", "<", "a + 1"), "Mathlib.Algebra.Order.Monoid.NatCast"
    ),
    "le_refl": Rule(("a",), (), Relation("a", "≤", "a"), _ORDER),
    "le_of_lt": Rule((), (Relation("a", "<", "b"),), Relation("a", "≤", "b"), _ORDER),
    "lt_of_le_of_lt": _transitive("≤", "<", "<"),
    "lt_of_lt_of_le": _transitive("<", "≤", "<"),
    "lt_trans": _transitive("<", "<", "<"),
    "le_trans": _transitive("≤", "≤", "≤"),
    "rfl": Rule((), (), Relation("a", "=", "a"), "Init.Prelude"),
    "Eq.symm": Rule((), (Relation("b", "=", "a"),), Relation("a", "=", "b"), "Init.Prelude"),
    "Eq.trans": _transitive("=", "=", "=", "Init.Prelude"),
}


def _rule(name: str, earlier: dict[str, Claim]) -> Rule | None:
    if name in _RULES:
        return _RULES[name]
    claim = earlier.get(name)
    if not claim or claim.quantifiers:
        return None
    premises = tuple(rel for _, rel in claim.assumptions)
    return Rule(claim.variables, premises, claim.goal, "previous declaration")


def _match(pattern: Relation, fact: Relation, values: dict[str, str]) -> dict[str, str] | None:
    """Extend a single substitution, respecting constants and repeated variables."""
    if pattern.op != fact.op:
        return None
    result = values.copy()
    for term, actual in ((pattern.left, fact.left), (pattern.right, fact.right)):
        head, _, suffix = term.partition(" ")
        if head.isdigit():
            if term != actual:
                return None
            continue
        if suffix:
            if not actual.endswith(" " + suffix):
                return None
            actual = actual.removesuffix(" " + suffix)
        if result.setdefault(head, actual) != actual:
            return None
    return result


def resolve(
    reason: str,
    variables: list[str],
    assumptions: dict[str, Relation],
    earlier: dict[str, Claim],
    *,
    goal: Relation | None = None,
) -> Relation | None:
    """Check explicit applications without deriving missing premises from the goal."""
    name, *args = reason.split()
    if not args and name in assumptions:
        return assumptions[name]
    rule = _rule(name, earlier)
    if rule is None:
        return None
    if name == "rfl":
        return goal if not args and goal and goal.op == "=" and goal.left == goal.right else None
    n = len(rule.parameters)
    if len(args) != n + len(rule.premises) or not set(args[:n]) <= set(variables):
        return None
    values = dict(zip(rule.parameters, args[:n]))
    for required, given in zip(rule.premises, args[n:]):
        if given not in assumptions:
            return None
        match = _match(required, assumptions[given], values)
        if match is None:
            return None
        values = match
    return substitute(rule.conclusion, values)


def _bindings(rule: Rule, goal: Relation, facts: dict[Relation, str]):
    """Infer parameters from the goal, then learn intermediate terms from facts."""
    start = _match(rule.conclusion, goal, {})
    if start is None:
        return
    needed = set(rule.parameters)
    for rel in rule.premises:
        needed.update(free_names(rel))
    # Retain a partial binding when a later premise could fix the missing term.
    choices = {frozenset(start.items()): start}
    for premise in rule.premises:
        names = free_names(premise)
        for current in list(choices.values()):
            if names <= current.keys():
                continue
            for rel in facts:
                extended = _match(premise, rel, current)
                if extended is not None:
                    choices[frozenset(extended.items())] = extended
    for values in choices.values():
        if needed <= values.keys():
            yield values


def candidates(
    goal: Relation,
    variables: list[str],
    assumptions: dict[str, Relation],
    earlier: dict[str, Claim],
) -> list[dict]:
    """Prefer fully supplied applications. Partial ones describe unproved premises."""
    complete = [
        {
            "reference": name,
            "type": str(goal),
            "origin": "assumption",
            "remaining": [],
            "bindings": {},
            "evidence": [name],
            "verified": False,
        }
        for name, rel in assumptions.items()
        if rel == goal
    ]
    partial = []
    facts = {rel: name for name, rel in reversed(assumptions.items())}
    for name in (*_RULES, *earlier):
        rule = _rule(name, earlier)
        if rule is None:
            continue
        for values in _bindings(rule, goal, facts):
            params = [values[key] for key in rule.parameters]
            if not set(params) <= set(variables):
                continue
            required = [substitute(p, values) for p in rule.premises]
            evidence = [facts[p] for p in required if p in facts]
            remaining = [str(p) for p in required if p not in facts]
            args = [facts.get(p, f"?p{i}") for i, p in enumerate(required, 1)]
            matches = partial if remaining else complete
            matches.append(
                {
                    "reference": " ".join([name, *params, *args]),
                    "type": str(goal),
                    "origin": rule.origin,
                    "remaining": remaining,
                    "bindings": values,
                    "evidence": evidence,
                    "verified": False,
                }
            )
    return complete or partial


def branches(theorem: Theorem):
    """Derive branch-local claims. No facts from a sibling branch are in scope."""
    split, claim = theorem.split, theorem.claim
    if split is None:
        yield None, 0, theorem
        return
    first, second = split.names
    if split.kind == "cases":
        rel = dict(claim.assumptions).get(split.target)
        if not rel or rel.op != "≤" or theorem.actions or claim.quantifiers:
            raise ParseError(split.line, split.target, "a ≤ assumption of an unquantified claim")

        def with_fact(name, op):
            return replace(
                claim,
                assumptions=(*claim.assumptions, (name, replace(rel, op=op))),
                assumption_lines=(*claim.assumption_lines, split.line),
            )

        labels = ("lt", "eq")
        left, right = with_fact(first, "<"), with_fact(second, "=")
    else:
        n = split.target
        if (
            claim.domain != "ℕ"
            or claim.quantifiers != (("∀", n),)
            or [(a.kind, a.term) for a in theorem.actions] != [("take", n)]
            or n in (first, second, claim.name)
            or free_names(claim.goal) != {n}
        ):
            raise ParseError(split.line, n, "induction on the sole bound natural variable")
        labels = ("zero", "succ")
        left = replace(claim, quantifiers=(), goal=substitute(claim.goal, {n: "0"}))
        right = replace(
            claim,
            quantifiers=(),
            variables=(first,),
            variables_line=split.line,
            assumptions=((second, substitute(claim.goal, {n: first})),),
            assumption_lines=(split.line,),
            goal=substitute(claim.goal, {n: first + " + 1"}),
        )
    for label, local, start, end in (
        (labels[0], left, 0, split.boundary),
        (labels[1], right, split.boundary, len(theorem.steps)),
    ):
        yield label, start, Theorem(local, (), theorem.steps[start:end], theorem.line)


def natural_rules(goal: Relation, assumptions: dict[str, Relation]) -> dict[str, Relation]:
    results = {"Nat.zero_le _": Relation("0", "≤", goal.right)}
    for name, rel in assumptions.items():
        if rel.op == "≤":
            results[f"Nat.succ_le_succ {name}"] = Relation(
                rel.left + " + 1", "≤", rel.right + " + 1"
            )
    return results


def analyze(doc: Document, source: str) -> dict:
    rev = revision(source)
    lines = source.split("\n")
    diagnostics, obligations, declarations = [], [], []
    earlier: dict[str, Claim] = {}
    incomplete = set()

    for original, theorem in zip(doc, unfold(doc)):
        result = {
            "name": theorem.claim.name,
            "statement": statement(original.claim),
            "steps": [],
            "dependencies": [],
            "localChecksPassed": True,
        }
        for label, offset, local in branches(theorem):
            context, dependencies, issues, holes = _check_chain(
                local, earlier, incomplete, rev, lines, label, offset
            )
            result["steps"].extend(context)
            for dep in dependencies:
                if dep not in result["dependencies"]:
                    result["dependencies"].append(dep)
            diagnostics.extend(issues)
            obligations.extend(holes)
            if issues:
                incomplete.add(theorem.claim.name)
                result["localChecksPassed"] = False
        for step, raw in zip(result["steps"], original.steps):
            if step["goal"] != str(raw.goal):
                step["writtenGoal"] = str(raw.goal)
        declarations.append(result)
        earlier[theorem.claim.name] = theorem.claim
    return {
        "revision": rev,
        "declarations": declarations,
        "definitions": [
            {"name": d.name, "parameter": d.parameter, "type": "ℝ → ℝ", "body": d.body}
            for d in doc.definitions
        ],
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


def _check_chain(
    theorem: Theorem,
    earlier: dict[str, Claim],
    incomplete: set[str],
    rev: str,
    lines: list[str],
    label: str | None,
    offset: int,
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
        if (
            not names and claim.domain == "ℝ"
        ):  # Lean may default a purely numeric comparison to Nat.
            issue("type.ambiguous", line, "a real variable in the comparison", str(rel))
        elif missing := names.difference(scope):
            issue("scope.unbound", line, "bound real variables", sorted(missing))

    names = [(claim.name, theorem.line)]
    names.extend((x, claim.variables_line) for x in variables)
    names.extend((x, line) for (x, _), line in zip(claim.assumptions, claim.assumption_lines))
    names.extend((x, claim.goal_line) for _, x in claim.quantifiers)
    taken = set(earlier) | set(_RULES) | {"sorry", "admit"}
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
    chain = "="
    for index, step in enumerate(theorem.steps, offset + 1):
        sid = f"s{index}"
        goal, reason = step.goal, step.reason
        check_relation(goal, variables, step.line)
        if previous is not None and previous != goal.left:
            issue("proof.disconnected", step.line, previous, goal.left, step=sid)
        previous = goal.right
        if chain == "=" or goal.op == "<":
            chain = goal.op
        context = {
            "step": sid,
            "line": step.line,
            "goal": str(goal),
            "reason": reason,
            "variables": {x: claim.domain for x in variables},
            "assumptions": {key: str(rel) for key, rel in assumptions.items()},
            "witnesses": values,
        }
        if label:
            context["branch"] = label
            context["branchGoal"] = str(target)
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
        if claim.domain == "ℕ":
            actual = natural_rules(goal, assumptions).get(reason)
            if actual is None:
                actual = resolve(reason, variables, assumptions, {}, goal=goal)
        else:
            actual = resolve(reason, variables, assumptions, earlier, goal=goal)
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

    result = Relation(theorem.steps[0].goal.left, chain, previous)
    if result != target:
        issue("proof.conclusion_mismatch", theorem.steps[-1].line, str(target), str(result))
    return steps, dependencies, diagnostics, obligations
