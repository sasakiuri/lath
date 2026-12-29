"""Public algebra examples. Retain the implicit carrier and structure arguments."""

from functools import partial

from tests import formal_functions
from tools.formal_projects import require


LIBRARY = "Mathlib.Algebra.Group.Basic"
preview = partial(formal_functions.preview, library=LIBRARY)
recover = partial(formal_functions.recover, library=LIBRARY)


def applied(graph, count, kind):
    """Read the binder prefix and every application operand, including instances."""
    nodes = graph["nodes"]

    def term(index):
        node = nodes[index]
        match node["kind"]:
            case "sort":
                return node["level"]
            case "bvar":
                return node["index"]
            case "const":
                return node["name"]
            case "app":
                args = []
                while nodes[index]["kind"] == "app":
                    args.append(term(nodes[index]["argument"]))
                    index = nodes[index]["function"]
                return [term(index), *reversed(args)]
            case other:
                raise ValueError(f"Unexpected algebra operand {other}")

    prefix = []
    index = graph["root"]
    for _ in range(count):
        node = nodes[index]
        require(node["kind"] == kind, "Changed algebra binder")
        prefix.append((node["name"], node["binderInfo"].removeprefix("Lean.BinderInfo."),
                       term(node["domain"])))
        index = node["body"]
    return prefix, term(index)


def product(carrier, semigroup, a, b):
    return ["Mul.mul", carrier, ["Semigroup.toMul", carrier, semigroup], a, b]


def unit(carrier, monoid):
    return ["One.one", carrier, ["Monoid.toOne", carrier, monoid]]


def selection(row, *, monoid):
    """The two structures occupy indices 3 and 2 under a and b."""
    universe = ("A", "implicit", {"succ": {"param": "u"}})
    structure = "CommMonoid" if monoid else "CommSemigroup"
    prefix = [universe, ("p", "default" if monoid else "instImplicit", [structure, 0]),
              ("q", "instImplicit" if monoid else "default", [structure, 1]),
              ("a", "default", 2), ("b", "default", 3)]
    domains, goal = applied(row["typeExpr"], 5, "forall")
    arguments, body = applied(row["bodyExpr"], 5, "lambda")
    require(domains == arguments == prefix, "Changed operation selection")
    if monoid:
        p, q = ["CommMonoid.toMonoid", 4, 3], ["CommMonoid.toMonoid", 4, 2]
        left = ["Eq", 4, product(4, ["Monoid.toSemigroup", 4, q], unit(4, q), 1), 1]
        right = ["Eq", 4, product(4, ["Monoid.toSemigroup", 4, p], 0, unit(4, p)), 0]
        laws = [["Monoid.one_mul", 4, q, 1], ["Monoid.mul_one", 4, p, 0]]
    else:
        def exchange(index):
            semigroup = ["CommSemigroup.toSemigroup", 4, index]
            return ["Eq", 4, product(4, semigroup, 1, 0), product(4, semigroup, 0, 1)]
        left, right = exchange(3), exchange(2)
        laws = [["CommSemigroup.mul_comm", 4, i, 1, 0] for i in (3, 2)]
    require(goal == ["And", left, right], "Changed carrier, operation or unit")
    require(body == ["And.intro", left, right, *laws], "Changed algebra proof")
    return laws
