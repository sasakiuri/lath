"""Find a shortest transitive chain and explain the resulting Lean proof."""

from collections import defaultdict, deque
from collections.abc import Callable
from dataclasses import replace

from .model import Relation
from .terms import Expr

_Fact = tuple[Relation, str]
_TRANS = {
    ("=", "="): "Eq.trans",
    ("≤", "≤"): "le_trans",
    ("≤", "<"): "lt_of_le_of_lt",
    ("<", "≤"): "lt_of_lt_of_le",
    ("<", "<"): "lt_trans",
}


def prove_chain(
    goal: Relation,
    assumptions: dict[str, Relation],
    spend: Callable[[], None],
    max_depth: int,
) -> tuple[str, list[dict]] | None:
    """Count assumption edges, including reversed equalities, against the depth limit."""
    if goal.op not in {"=", "≤", "<"} or max_depth < 1:
        return None
    edges = defaultdict(list)
    for name, rel in assumptions.items():
        try:
            Expr("name", name)
        except ValueError:
            continue
        if rel.op == "=":
            edges[rel.left].append((rel, name))
            if rel.left != rel.right:
                edges[rel.right].append((Relation(rel.right, "=", rel.left), name))
        elif goal.op != "=" and rel.op in {"≤", "<"}:
            edges[rel.left].append((rel, name))

    # A weak and a strict path to the same point have different continuations.
    # Store predecessors and build proof terms only for the winning path.
    parent: dict[Relation, tuple[Relation | None, _Fact]] = {}
    queue = deque([(None, 0)])
    while queue:
        prefix, depth = queue.popleft()
        for edge, name in edges[goal.left if prefix is None else prefix.right]:
            spend()
            op = edge.op
            if op == "=" and goal.op != "=":
                op = "≤"
            if prefix is not None and prefix.op == "<":
                op = "<"
            result = Relation(goal.left, op, edge.right)
            if result in parent:
                continue
            parent[result] = prefix, (edge, name)
            if result == goal or (goal.op == "≤" and result.right == goal.right):
                path = []
                while result is not None:
                    result, link = parent[result]
                    path.append(link)
                return _derive(goal, path[::-1], assumptions)
            if depth + 1 < max_depth:
                queue.append((result, depth + 1))
    return None


def _derive(
    goal: Relation, path: list[_Fact], assumptions: dict[str, Relation]
) -> tuple[str, list[dict]]:
    trace = []

    def apply(rule: str, meaning: str, target: Relation, *args: _Fact) -> _Fact:
        evidence = [term for _, term in args]
        terms = [f"({t})" if " " in t else t for t in evidence]
        term = " ".join([rule, *terms])
        trace.append(
            {
                "rule": rule,
                "goal": str(target),
                "meaning": meaning,
                "premises": [str(rel) for rel, _ in args],
                "evidence": evidence,
                "term": term,
            }
        )
        return target, term

    proof = None
    for edge, name in path:
        link = (assumptions[name], name)
        if link[0] != edge:
            link = apply("Eq.symm", "Reverse the equality.", edge, link)
        if goal.op != "=" and edge.op == "=":
            link = apply(
                "le_of_eq",
                "Equal values are weakly ordered.",
                replace(edge, op="≤"),
                link,
            )
        if proof is None:
            proof = link
            continue
        left, right = proof[0], link[0]
        rule = _TRANS[left.op, right.op]
        op = "<" if left.op == "<" else right.op
        target = Relation(left.left, op, right.right)
        proof = apply(
            rule, f"Chain the two relations through {left.right}.", target, proof, link
        )

    assert proof is not None
    if proof[0].op == "<" and goal.op == "≤":
        proof = apply("le_of_lt", "Weaken the strict bound.", goal, proof)
    if not trace:
        apply(proof[1], "Use the given assumption.", goal)
    return proof[1], trace
