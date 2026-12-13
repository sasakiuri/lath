"""Deterministic, bounded proof construction. Only Lean can certify a result."""

from .algebra import RuleApplication, applications
from .chains import TRANSITIVE, prove_chain
from .model import Claim, Relation
from .normalize import normalize_equality
from .rules import DEFAULT_BUDGET, Budget, Exhausted, candidates, natural_rules
from .terms import expr
from .vocabulary import method_for

MAX_DEPTH = 8

_MEANING = {
    "rfl": "Both endpoints coincide after unfolding definitions.",
    "Eq.symm": "Reverse the equality.",
    "le_of_lt": "Weaken a strict inequality.",
    "le_of_eq": "Equal values are weakly ordered.",
    "le_refl": "Every value is weakly bounded by itself.",
    "lt_add_one": "Adding one strictly increases a number.",
    "Nat.zero_le": "Zero is the least natural number.",
    "Nat.succ_le_succ": "Successor preserves natural order.",
}


def _inference(hit: dict) -> dict:
    head = hit["reference"].split()[0]
    origin = hit["origin"]
    if origin == "assumption":
        meaning = "The assumption has the required type."
    elif origin == "previous declaration":
        meaning = "Instantiate the earlier theorem and supply its premises."
    else:
        meaning = _MEANING.get(head, "Compose the comparisons through their shared endpoint.")
    return {
        "rule": head,
        "goal": hit["type"],
        "term": hit["reference"],
        "meaning": hit.get("meaning", meaning),
        "premises": hit.get("premises", []),
        "evidence": hit["evidence"],
        "bindings": hit["bindings"],
        "structure": hit.get("structure"),
    }


def _application(term, target, origin, **info):
    return {
        "reference": term,
        "type": str(target),
        "origin": origin,
        "remaining": [],
        "premises": [],
        "evidence": [],
        "bindings": {},
        "verified": False,
        **info,
    }


_CASTS = {"<": "Nat.cast_lt", "≤": "Nat.cast_le", "=": "Nat.cast_inj"}
CAST_HEADS = {f"{head}.{direction}" for head in _CASTS.values() for direction in ("mp", "mpr")}


def _structural(target, domain, assumptions, spend, guided):
    """The natural embedding preserves order and reflects comparisons on its image."""
    if domain == "ℕ":
        spend()
        left, right = expr(target.left), expr(target.right)
        inheriting = left.op == right.op == "cast"
        if inheriting:
            sources = [Relation(str(left.args[0]), target.op, str(right.args[0]))]
        else:
            sources = []
            for fact in assumptions.values():
                spend()
                if fact.op == target.op and expr(fact.left).op == "cast":
                    inner = Relation(
                        str(expr(fact.left).args[0]), fact.op, str(expr(fact.right).args[0])
                    )
                    if inner == target:
                        sources.append(fact)
                        break
        for need in sources:
            name = _CASTS[target.op] + (".mpr" if inheriting else ".mp")
            rel = need if inheriting else target
            yield RuleApplication(
                name,
                (),
                (need,),
                "The canonical embedding of naturals into reals preserves "
                "and reflects this relation.",
                {"m": rel.left, "n": rel.right},
                "ℕ → ℝ, CharZero",
            )
        if inheriting:
            return
    yield from applications(target, domain, spend)
    if target.op == "≤":
        compound = any(expr(t).args for t in (target.left, target.right))
        for name, relation in (("le_of_lt", "<"), ("le_of_eq", "=")):
            if name in guided or (name == "le_of_eq" and compound):
                spend()
                yield RuleApplication(
                    name,
                    (),
                    (Relation(target.left, relation, target.right),),
                    _MEANING[name],
                    {},
                    "Preorder",
                )


def _arguments(term):
    """Read arguments at the outer application level of a parsed proof."""
    args = []
    depth = 0
    start = 0
    for i, char in enumerate(term + " "):
        depth += (char == "(") - (char == ")")
        if depth == 0 and char == " ":
            args.append(term[start:i])
            start = i + 1
    return args[1:]


def search(
    goal: Relation,
    domain: str,
    variables: list[str],
    assumptions: dict[str, Relation],
    earlier: dict[str, Claim],
    *,
    limit: int = DEFAULT_BUDGET,
    premise: Relation | None = None,
    requested: str | None = None,
    rules: frozenset[str] | None = None,
) -> dict:
    """Find a proof, optionally requiring one premise or a particular proof term.

    A 'since' clause filters applications. It never adds a fact to the context.
    Named rules restrict only the final inference. Algebraic normalization
    has its own name because its last Lean operation varies with the goal.
    The depth and work limits also apply to unsuccessful branches.
    """
    budget = Budget(limit)
    previous = {k: v for k, v in earlier.items() if v.domain == domain}
    hits = []
    partial = []
    partial_refs = set()
    truncated = False

    def solve(target, depth, wanted=None, path=()):
        nonlocal truncated
        if depth > MAX_DEPTH:
            truncated = True
            return None
        required = premise if depth == 0 else None
        selected = rules if depth == 0 else None
        if target in path:
            return None

        def permits(name):
            return selected is None or name in selected

        def eligible(hit):
            return required is None or str(required) in hit["premises"]

        def accept(hit, trace):
            if depth == 0 and (method := method_for(hit["reference"], hit["origin"])):
                hit["method"] = method
            if hit["remaining"]:
                if depth == 0 and (selected is None or hit["reference"] not in partial_refs):
                    partial_refs.add(hit["reference"])
                    partial.append(hit)
                return None
            if wanted and hit["reference"] != wanted:
                return None
            if depth == 0:
                hits.append(hit)
            return hit["reference"], trace

        direct = candidates(
            target, variables, assumptions, previous, spend=budget.spend, rules=selected
        )
        if domain == "ℕ":
            nat = []
            for ref, conclusion in natural_rules(target, assumptions).items():
                budget.spend()
                if conclusion == target and permits(ref.split()[0]):
                    arg = ref.split()[1]
                    nat.append(
                        _application(
                            ref,
                            target,
                            "Lean.Init",
                            evidence=[arg] if arg in assumptions else [],
                            premises=[str(assumptions[arg])] if arg in assumptions else [],
                        )
                    )
            direct = nat + direct
        first = None
        for hit in direct:
            hit.setdefault("premises", [])
            if not eligible(hit):
                continue
            step = _inference(hit)
            hit["meaning"] = step["meaning"]
            result = accept(hit, [step])
            if result and not first:
                first = result
        if first:
            return first

        def compose(heads):
            chain = prove_chain(target, assumptions, budget.spend, MAX_DEPTH, rules=heads)
            if chain:
                term, trace = chain
                last = trace[-1]
                hit = _application(
                    term,
                    target,
                    "order chain",
                    evidence=last["evidence"],
                    premises=last["premises"],
                    meaning=last["meaning"],
                )
                return accept(hit, trace)

        if required is None and (result := compose(selected)):
            return result

        head = wanted.partition(" ")[0] if wanted else None
        guided = selected if selected is not None else ({head} if head else set())
        for app in _structural(target, domain, assumptions, budget.spend, guided):
            if not permits(app.name):
                continue
            if required is not None and required not in app.premises:
                continue
            if wanted and app.name != head:
                continue
            supplied = _arguments(wanted)[len(app.args) :] if wanted else []
            if wanted and len(supplied) != len(app.premises):
                continue
            args, evidence, remaining, trace = [], [], [], []
            for i, need in enumerate(app.premises, 1):
                argument = supplied[i - 1] if supplied else None
                if argument and argument.startswith("("):
                    argument = argument[1:-1]
                found = solve(need, depth + 1, argument, (*path, target))
                if not found:
                    remaining.append(str(need))
                    args.append(f"?p{i}")
                    continue
                proof, steps = found
                trace.extend(steps)
                evidence.append(proof)
                args.append(f"({proof})" if " " in proof else proof)
            term = " ".join([app.name, *app.args, *args])
            hit = _application(
                term,
                target,
                "Mathlib",
                meaning=app.meaning,
                structure=app.structure,
                bindings=app.bindings,
                premises=list(map(str, app.premises)),
                evidence=evidence,
                remaining=remaining,
            )
            if result := accept(hit, [*trace, _inference(hit)]):
                return result

        equality = required is None and target.op == "=" and expr(target.left).op != "cast"
        if equality and permits("Eq.symm"):
            reverse = Relation(target.right, "=", target.left)
            for app in applications(reverse, domain, budget.spend):
                if app.premises:
                    continue
                proof = " ".join([app.name, *app.args])
                step = _application(
                    proof,
                    reverse,
                    "Mathlib",
                    meaning=app.meaning,
                    structure=app.structure,
                    bindings=app.bindings,
                )
                hit = _application(
                    f"Eq.symm ({proof})",
                    target,
                    "Init.Prelude",
                    premises=[str(reverse)],
                    evidence=[proof],
                )
                if result := accept(hit, [_inference(step), _inference(hit)]):
                    return result
        if equality and permits("normalization"):
            normalized = normalize_equality(target, budget.spend)
            if normalized:
                term, trace = normalized
                hit = _application(
                    term,
                    target,
                    "normalization",
                    meaning="Reduce both sides to the same sum of products.",
                    premises=trace[-1]["premises"],
                    evidence=trace[-1]["evidence"],
                )
                if result := accept(hit, trace):
                    return result
        # Transport local equalities under arithmetic operators. Try this
        # after normalization so that purely algebraic goals keep a short proof.
        if (
            target.op == "="
            and permits("congr")
            and ("congr" in guided or any(fact.op == "=" for fact in assumptions.values()))
        ):
            left, right = expr(target.left), expr(target.right)
            ops = {"+": "Add.add", "*": "Mul.mul", "^": "HPow.hPow"}
            if left.op == right.op and left.op in ops:
                needs = [
                    Relation(str(x), "=", str(y))
                    for x, y in zip(left.args, right.args, strict=True)
                ]
                if required is None or required in needs:
                    parts, trace, remaining, evidence = [], [], [], []
                    for i, need in enumerate(needs, 1):
                        found = solve(need, depth + 1, path=(*path, target))
                        if not found:
                            if "congr" not in guided:
                                break
                            remaining.append(str(need))
                            parts.append(f"?p{i}")
                            continue
                        proof, steps = found
                        trace.extend(steps)
                        evidence.append(proof)
                        parts.append(proof)
                    if len(parts) == 2:
                        a, b = (f"({p})" if " " in p else p for p in parts)
                        term = f"congr (congrArg {ops[left.op]} {a}) {b}"
                        hit = _application(
                            term,
                            target,
                            "Init.Prelude",
                            meaning="Replace equal arguments under the same operation.",
                            evidence=evidence,
                            premises=list(map(str, needs)),
                            remaining=remaining,
                        )
                        if result := accept(hit, [*trace, _inference(hit)]):
                            return result
        # A named transitivity proof can pass over a shorter path or split a
        # longer one at another pivot. Try that derivation during exact replay.
        if required is None and head in TRANSITIVE and permits(head):
            return compose(frozenset({head}))
        return None

    try:
        proof = solve(goal, 0, requested)
        status = "found" if proof else "depth_limit" if truncated else "unresolved"
    except Exhausted:
        status, proof = "budget_exhausted", None
    failure = {
        "unresolved": "No matching rule with all premises proved.",
        "depth_limit": "The proof depth limit was reached.",
        "budget_exhausted": "The search work limit was reached.",
    }
    return {
        "status": status,
        "failure": failure.get(status),
        "work": budget.work,
        "budget": limit,
        "maxDepth": MAX_DEPTH,
        "term": proof[0] if proof else None,
        "inferences": proof[1] if proof else [],
        "candidates": hits or sorted(partial, key=lambda h: len(h["remaining"])),
    }
