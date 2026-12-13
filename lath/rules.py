"""Local rule signatures and consistent structural variable bindings."""

from dataclasses import dataclass

from .model import Claim, Relation
from .terms import expr, match

DEFAULT_BUDGET = 512


class Exhausted(Exception):
    pass


@dataclass
class Budget:
    limit: int
    work: int = 0

    def __post_init__(self):
        if type(self.limit) is not int or not 0 <= self.limit <= 4096:
            raise ValueError("budget must be between 0 and 4096")

    def spend(self):
        if self.work >= self.limit:
            raise Exhausted
        self.work += 1


def substitute(rel: Relation, values: dict[str, str]) -> Relation:
    bindings = {name: expr(term) for name, term in values.items()}
    return Relation(
        str(expr(rel.left).subst(bindings)), rel.op, str(expr(rel.right).subst(bindings))
    )


def free_names(rel: Relation) -> set[str]:
    return expr(rel.left).names() | expr(rel.right).names()


@dataclass(frozen=True)
class Rule:
    """A homogeneous specialization of a lemma. Only parameters are explicit terms."""

    parameters: tuple[str, ...]
    premises: tuple[Relation, ...]
    conclusion: Relation
    origin: str
    binders: tuple[str, ...] = ()  # Universal arguments follow the hypotheses.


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
    "le_of_eq": Rule((), (Relation("a", "=", "b"),), Relation("a", "≤", "b"), _ORDER),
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
    if not claim or any(q != "∀" for q, _ in claim.quantifiers):
        return None
    premises = tuple(rel for _, rel in claim.assumptions)
    return Rule(
        claim.variables,
        premises,
        claim.goal,
        "previous declaration",
        tuple(x for _, x in claim.quantifiers),
    )


def _match(pattern: Relation, fact: Relation, values: dict[str, str]) -> dict[str, str] | None:
    """Extend a single substitution, respecting constants and repeated variables."""
    if pattern.op != fact.op:
        return None
    bindings = {k: expr(v) for k, v in values.items()}
    for pattern_term, actual in ((pattern.left, fact.left), (pattern.right, fact.right)):
        bindings = match(expr(pattern_term), expr(actual), bindings)
        if bindings is None:
            return None
    return {k: str(v) for k, v in bindings.items()}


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
    end = n + len(rule.premises)
    values = dict(zip(rule.parameters, args[:n]))
    values.update(zip(rule.binders, args[end:]))
    if len(args) != end + len(rule.binders) or not set(values.values()) <= set(variables):
        return None
    for required, given in zip(rule.premises, args[n:end]):
        if given not in assumptions:
            return None
        match = _match(required, assumptions[given], values)
        if match is None:
            return None
        values = match
    return substitute(rule.conclusion, values)


def _bindings(rule: Rule, goal: Relation, facts: dict[Relation, str], spend):
    """Infer parameters from the goal, then learn intermediate terms from facts."""
    start = _match(rule.conclusion, goal, {})
    if start is None:
        return
    needed = set(rule.parameters + rule.binders)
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
                spend()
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
    spend=None,
    *,
    rules: frozenset[str] | None = None,
) -> list[dict]:
    """Prefer fully supplied applications. Partial ones describe unproved premises."""
    if spend is None:
        spend = Budget(DEFAULT_BUDGET).spend
    for _ in assumptions:
        spend()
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
        if rules is None and rel == goal
    ]
    partial = []
    facts = {rel: name for name, rel in reversed(assumptions.items())}
    # Filter before preferring complete applications. An unrelated assumption
    # or earlier theorem must not hide a missing premise of the selected rule.
    names = (*_RULES, *earlier) if rules is None else _RULES
    for name in names:
        spend()
        if rules is not None and name not in rules:
            continue
        rule = _rule(name, earlier)
        if rule is None:
            continue
        for values in _bindings(rule, goal, facts, spend):
            spend()
            params = [values[key] for key in rule.parameters + rule.binders]
            if any(expr(p).op == "cast" or expr(p).names().difference(variables) for p in params):
                continue
            params = [f"({p})" if " " in p else p for p in params]
            required = [substitute(p, values) for p in rule.premises]
            evidence = [facts[p] for p in required if p in facts]
            remaining = [str(p) for p in required if p not in facts]
            args = [facts.get(p, f"?p{i}") for i, p in enumerate(required, 1)]
            n = len(rule.parameters)
            matches = partial if remaining else complete
            matches.append(
                {
                    "reference": " ".join([name, *params[:n], *args, *params[n:]]),
                    "type": str(goal),
                    "origin": rule.origin,
                    "remaining": remaining,
                    "premises": list(map(str, required)),
                    "bindings": values,
                    "evidence": evidence,
                    "verified": False,
                }
            )
    return (complete or partial) if rules is None else complete + partial


def natural_rules(goal: Relation, assumptions: dict[str, Relation]) -> dict[str, Relation]:
    results = {}
    if expr(goal.left).op == "cast":
        return results
    results["Nat.zero_le _"] = Relation("0", "≤", goal.right)
    for name, rel in assumptions.items():
        if rel.op == "≤" and expr(rel.left).op != "cast":
            results[f"Nat.succ_le_succ {name}"] = Relation(
                str(expr(f"({rel.left}) + 1")), "≤", str(expr(f"({rel.right}) + 1"))
            )
    return results
