"""Local proof diagnostics. Passing these checks alone never certifies a theorem."""

from dataclasses import replace
from hashlib import sha256

from .algebra import HEADS, applications
from .definitions import unfold
from .inference import CAST_HEADS, search
from .model import Claim, Document, ParseError, Relation, Theorem
from .rules import (
    _RULES,
    DEFAULT_BUDGET,
    Budget,
    candidates,
    free_names,
    natural_rules,
    resolve,
    substitute,
)
from .terms import expr
from .vocabulary import METHODS, method_for

__all__ = [
    "analyze",
    "branches",
    "candidates",
    "materialize",
    "naturalize",
    "resolve",
    "revision",
    "statement",
]


def revision(source: str) -> str:
    return sha256(source.encode()).hexdigest()


def statement(claim: Claim) -> str:
    """Read the claim back independently of Lean's theorem header syntax."""
    prefix = "".join(f"∀ {name} : {claim.domain}, " for name in claim.variables)
    prefix += "".join(f"{rel} → " for _, rel in claim.assumptions)
    prefix += "".join(f"{q} {name} : {claim.domain}, " for q, name in claim.quantifiers)
    return prefix + str(claim.goal)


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


def analyze(doc: Document, source: str = "", *, budget: int = DEFAULT_BUDGET) -> dict:
    Budget(budget)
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
                local, earlier, incomplete, rev, lines, label, offset, budget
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
    if code in ("proof.unresolved", "proof.search_limit"):
        return f"{actual} The goal {expected} remains open."
    if code == "proof.hole":
        return f"The placeholder {actual} leaves {expected} unproved."
    if code == "proof.conclusion_mismatch":
        return f"The chain gives {actual}. The target is {expected}."
    if code == "scope.witness":
        return f"The witness {actual} uses a variable that is not yet in scope."
    if code == "scope.unbound":
        return f"Unbound variables: {', '.join(actual)}."
    return f"Expected {expected}, got {actual}."


def _check_chain(
    theorem: Theorem,
    earlier: dict[str, Claim],
    incomplete: set[str],
    rev: str,
    lines: list[str],
    label: str | None,
    offset: int,
    budget: int,
):
    diagnostics, obligations = [], []
    claim = theorem.claim
    variables = list(claim.variables)
    assumptions = dict(claim.assumptions)
    dependencies, steps = [], []

    def issue(code, line, expected, actual, **extra):
        code_text = lines[line - 1].partition("--")[0] if 0 < line <= len(lines) else ""
        location = {"line": line, "text": code_text.strip()}
        if "step" in extra and (
            ":=" in code_text or " by " in code_text or code_text.startswith("by ")
        ):
            marker = ":=" if ":=" in code_text else "by " if code_text.startswith("by ") else " by "
            offset = code_text.find(marker) + len(marker)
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
            issue("scope.unbound", line, "bound variables", sorted(missing))

    names = [(claim.name, theorem.line)]
    names.extend((x, claim.variables_line) for x in variables)
    names.extend((x, line) for (x, _), line in zip(claim.assumptions, claim.assumption_lines))
    names.extend((x, claim.goal_line) for _, x in claim.quantifiers)
    taken = (
        set(earlier)
        | set(_RULES)
        | HEADS
        | {"sorry", "admit", "auto", "congr", "congrArg", "congrFun"}
    )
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
        elif expr(action.term).names().difference(variables):
            issue("scope.witness", action.line, list(variables), action.term)
        else:
            values[name] = action.term

    target = substitute(claim.goal, values)
    previous = None
    chain = "="
    compatible = {k: v for k, v in earlier.items() if v.domain == claim.domain}
    available = {k: v for k, v in compatible.items() if k not in incomplete}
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
            "domain": "ℝ" if expr(goal.left).op == "cast" else claim.domain,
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
        if step.needs_proof:
            if step.method:
                context["method"] = step.method
            if step.premise:
                context["since"] = str(step.premise)
                if missing := free_names(step.premise).difference(variables):
                    issue(
                        "scope.unbound",
                        step.premise_line or step.line,
                        "bound variables",
                        sorted(missing),
                        step=sid,
                    )
            completion = search(
                goal,
                claim.domain,
                variables,
                assumptions,
                available,
                limit=budget,
                premise=step.premise,
                rules=METHODS[step.reason] if step.by_method else None,
            )
            if step.method and completion["failure"]:
                completion["failure"] = (
                    f"Could not justify {goal} by {step.method}. " + completion["failure"]
                )
            context["completion"] = completion
            if completion["status"] != "found":
                obligations.append({"declaration": claim.name, **context})
                issue(
                    "proof.unresolved"
                    if completion["status"] == "unresolved"
                    else "proof.search_limit",
                    step.premise_line or step.line,
                    str(goal),
                    completion["failure"],
                    step=sid,
                )
            for inference in completion["inferences"]:
                name = inference["rule"]
                if name in available and name not in dependencies:
                    dependencies.append(name)
            continue
        ref = reason.split()[0]
        if ref in earlier:
            if ref not in dependencies:
                dependencies.append(ref)
            if ref in incomplete:
                issue("proof.incomplete_dependency", step.line, "complete lemma", ref, step=sid)
        actual = natural_rules(goal, assumptions).get(reason) if claim.domain == "ℕ" else None
        if actual is None:
            actual = resolve(reason, variables, assumptions, compatible, goal=goal)
        if actual is None and ref in HEADS | CAST_HEADS | set(_RULES) | set(available) | {
            "congr",
            "congrArg",
            "congrFun",
        }:
            # Imported proof terms must be reproducible, including their arguments.
            # Explicit proofs do not require automatic completion to be enabled.
            replay = search(
                goal, claim.domain, variables, assumptions, available, requested=reason, limit=4096
            )
            if replay["status"] == "found":
                actual = goal
                context["inferences"] = replay["inferences"]
                for inference in replay["inferences"]:
                    name = inference["rule"]
                    if name in available and name not in dependencies:
                        dependencies.append(name)
        if actual is None:
            issue("proof.unknown_reason", step.line, str(goal), reason, step=sid)
        elif actual != goal:
            # Keep a reference to the supplied evidence, even when its type
            # differs from the intended goal. Suggestions are never verified.
            hint = reason if ref in assumptions or ref in earlier else f"Lean {reason}"
            if step.backend or hint in METHODS:
                hint = f"Lean {reason}"
            issue(
                "proof.reason_type_mismatch",
                step.line,
                str(goal),
                {"reference": reason, "type": str(actual)},
                step=sid,
                suggestion={"replaceStepWith": f"{actual}  by {hint}", "verified": False},
            )

    result = Relation(theorem.steps[0].goal.left, chain, previous)
    if result != target:
        issue("proof.conclusion_mismatch", theorem.steps[-1].line, str(target), str(result))
    return steps, dependencies, diagnostics, obligations


def materialize(
    doc: Document, report: dict | None = None, *, budget: int = DEFAULT_BUDGET
) -> Document:
    """Replace automatic steps with proof terms in the original, folded document."""
    if report is None:
        report = analyze(doc, budget=budget)
    for issue in report.get("diagnostics", []):
        if issue["code"] not in ("proof.hole", "proof.incomplete_dependency"):
            raise ValueError(f"line {issue['source']['line']}: {issue['message']}")
    theorems = []
    for theorem, declaration in zip(doc, report["declarations"], strict=True):
        steps = []
        for step, context in zip(theorem.steps, declaration["steps"], strict=True):
            if step.needs_proof:
                proof = context["completion"]
                if proof["status"] != "found":
                    raise ValueError(f"line {step.line}: {proof['failure']} Open goal: {step.goal}")
                step = replace(
                    step, reason=proof["term"], by_method=False, premise=None, premise_line=None
                )
            steps.append(step)
        theorems.append(replace(theorem, steps=tuple(steps)))
    return replace(doc, theorems=tuple(theorems))


def naturalize(doc: Document, *, budget: int = DEFAULT_BUDGET) -> Document:
    """Choose a mathematical reading only if it reproduces the exact evidence."""
    Budget(budget)

    def propose(step):
        if not step.needs_proof and not step.backend:
            return method_for(step.reason)
        return None

    if not any(propose(step) for theorem in doc for step in theorem.steps):
        return doc

    def proposal(theorem, step, goal):
        method = propose(step)
        if not method:
            return step
        # Preserve a visible premise when it explains an entire conclusion.
        if len(theorem.steps) == 1 and theorem.split is None:
            for app in applications(goal, theorem.claim.domain):
                if app.name == step.reason.partition(" ")[0] and len(app.premises) == 1:
                    return replace(step, reason="auto", premise=app.premises[0])
        return replace(step, reason=method, by_method=True)

    expanded = unfold(doc)
    masked = []
    for theorem, local in zip(doc, expanded, strict=True):
        steps = tuple(
            proposal(theorem, step, unfolded.goal)
            for step, unfolded in zip(theorem.steps, local.steps, strict=True)
        )
        masked.append(replace(theorem, steps=steps))
    report = analyze(replace(doc, theorems=tuple(masked)), budget=budget)
    invalid_scopes = {
        issue["declaration"]
        for issue in report["diagnostics"]
        if issue["code"].startswith(("scope.", "type.", "proof.quantifier"))
    }
    theorems = []
    for theorem, local, proposed, declaration in zip(
        doc, expanded, masked, report["declarations"], strict=True
    ):
        steps = []
        for _, start, branch in branches(local):
            for i, unfolded in enumerate(branch.steps, start):
                step, candidate = theorem.steps[i], proposed.steps[i]
                if candidate is step or theorem.claim.name in invalid_scopes:
                    steps.append(step)
                    continue
                context = declaration["steps"][i]
                completed = context["completion"]
                if completed["term"] == step.reason:
                    steps.append(candidate)
                    continue
                # A composed proof can also be the output of normalization.
                # Test that strategy using only the remaining work allowance.
                if unfolded.goal.op == "=" and candidate.method in {
                    "symmetry",
                    "transitivity",
                    "congruence",
                }:
                    method = "algebraic normalization"
                    retry = search(
                        unfolded.goal,
                        local.claim.domain,
                        list(context["variables"]),
                        dict(branch.claim.assumptions),
                        {},
                        limit=budget - completed["work"],
                        rules=METHODS[method],
                    )
                    if retry["term"] == step.reason:
                        steps.append(replace(step, reason=method, by_method=True))
                        continue
                # Preserve noncanonical witnesses and proofs beyond the budget.
                steps.append(replace(step, backend=True))
        theorems.append(replace(theorem, steps=tuple(steps)))
    return replace(doc, theorems=tuple(theorems))
