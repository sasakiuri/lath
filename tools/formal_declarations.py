"""Checked module inventories from the external Lean observer.

The numbered expressions are a transient inspection format. Their numbering
and sharing are immaterial to comparison. No record here authorizes a proof.
"""

from dataclasses import dataclass
import json
import re

from tools.formal_projects import digest, require


# A suffix of each record names earlier expressions in order.
CHILDREN = {"bound": 0, "constant": 0, "sort": 0, "apply": 2, "project": 1,
            "forall": 2, "function": 2, "let": 3, "natural": 0, "string": 0}
WIDTH = {"bound": 2, "constant": 3, "sort": 2, "apply": 3, "project": 4,
         "forall": 5, "function": 5, "let": 6, "natural": 2, "string": 2}
FIELDS = {"type", "name", "display", "content", "parameters", "reducibility",
          "protected", "instance", "simp", "statement", "unsafe", "partial"}


def checksum(data):
    return digest(json.dumps(data, sort_keys=True, ensure_ascii=False,
                             separators=(",", ":"), allow_nan=False).encode())


def natural(x):
    return type(x) is int and x >= 0


def valid_name(path, *, anonymous=False):
    return (isinstance(path, list) and (anonymous or bool(path))
            and all((isinstance(x, str) and x) or natural(x) for x in path))


def universe(u):
    if type(u) is int and u == 0:
        return frozenset()
    require(type(u) is list and len(u) >= 2, "Malformed level")
    if u[0] == "param":
        require(len(u) == 2 and valid_name(u[1]), "Invalid universe parameter")
        return frozenset((tuple(u[1]),))
    require((len(u) == 2 and u[0] == "succ") or (len(u) == 3 and u[0] in ("max", "imax")),
            "Unsupported level")
    return frozenset().union(*(universe(x) for x in u[1:]))


def operands(row):
    n = CHILDREN[row[0]]
    return row[len(row)-n:]


def check_node(row, index):
    require(isinstance(row, list) and row and isinstance(row[0], str)
            and WIDTH.get(row[0]) == len(row), "Malformed expression")
    kind = row[0]
    require(all(natural(i) and i < index for i in operands(row)), "Missing or cyclic operand")
    if kind in ("constant", "project"):
        require(valid_name(row[1]), "Invalid reference")
    if kind == "constant":
        require(isinstance(row[2], list), "Invalid instantiation")
        return frozenset().union(*(universe(u) for u in row[2]))
    if kind == "sort":
        return universe(row[1])
    if kind in ("function", "forall", "let"):
        require(valid_name(row[1], anonymous=True), "Invalid binder")
        if kind == "let":
            require(type(row[2]) is bool, "Unknown let dependency")
        else:
            require(row[2] in {"Lean.BinderInfo." + v for v in
                               ("default", "implicit", "strictImplicit", "instImplicit")},
                    "Unknown binder visibility")
    if kind in ("bound", "project"):
        require(natural(row[1 if kind == "bound" else 2]), "Invalid index")
    if kind == "natural":
        require(isinstance(row[1], str) and re.fullmatch(r"0|[1-9][0-9]*", row[1]),
                "Invalid natural")
    if kind == "string":
        require(isinstance(row[1], str), "Invalid string")
    return frozenset()


def roots(row):
    yield row["type"]
    content = row["content"]
    require(isinstance(content, list) and content, "Missing declaration content")
    kind = content[0]
    if kind == "definition":
        require(len(content) == 3 and (content[2] in ("abbrev", "opaque")
                or (natural(content[2]) and content[2] < 2**32)), "Invalid definition hints")
        yield content[1]
    elif kind == "theorem":
        require(len(content) == 2, "Missing proof")
        yield content[1]
    elif kind == "inductive":
        require(len(content) == 3 and natural(content[1]) and isinstance(content[2], list)
                and content[2] and all(map(valid_name, content[2])), "Invalid constructors")
    elif kind == "constructor":
        require(len(content) == 3 and valid_name(content[1]) and natural(content[2]),
                "Invalid constructor")
    elif kind == "recursor":
        require(len(content) == 4 and isinstance(content[1], list) and content[1]
                and all(map(valid_name, content[1])) and isinstance(content[2], list)
                and content[2] and type(content[3]) is bool, "Invalid recursor")
        for rule in content[2]:
            require(isinstance(rule, list) and len(rule) == 3 and valid_name(rule[0])
                    and natural(rule[1]), "Invalid recursor rule")
            yield rule[2]
    else:
        raise ValueError(f"Unsupported declaration {kind}")


@dataclass
class Inventory:
    module: str
    imports: list
    terms: list
    declarations: list

    def inspect(self):
        """Return order-sensitive structural hashes and check lexical closure."""
        levels, depths, hashes = [], [], []
        for i, row in enumerate(self.terms):
            local = check_node(row, i)
            children = operands(row)
            levels.append(local.union(*(levels[x] for x in children)) if children else local)
            needs = [depths[x] for x in children]
            if row[0] in ("function", "forall", "let"):
                needs[-1] = max(0, needs[-1] - 1)
            depths.append(row[1]+1 if row[0] == "bound" else max(needs, default=0))
            fields = row[:len(row)-len(children)]
            # Binder names are for display. The index and visibility are semantic.
            if row[0] in ("function", "forall", "let"):
                fields[1] = None
            hashes.append(checksum(fields + [hashes[x] for x in children]))

        pending, records, names = [], {}, set()
        for row in self.declarations:
            require(isinstance(row, dict) and set(row) == FIELDS and valid_name(row["name"]),
                    "Incomplete declaration")
            name = row["display"]
            require(isinstance(name, str) and name and name not in records
                    and tuple(row["name"]) not in names, "Duplicate or missing name")
            names.add(tuple(row["name"]))
            require(all(type(row[k]) is bool for k in ("simp", "protected", "unsafe", "partial"))
                    and (row["instance"] is None or natural(row["instance"]))
                    and row["reducibility"] in ("semireducible", "reducible", "irreducible",
                                                "implicit", "instance")
                    and isinstance(row["statement"], str) and row["statement"],
                    "Invalid declaration metadata")
            ps = row["parameters"]
            require(isinstance(ps, list) and all(map(valid_name, ps))
                    and len(ps) == len(set(map(tuple, ps))), "Invalid universes")
            params = set(map(tuple, ps))
            entries = list(roots(row))
            for j in entries:
                require(natural(j) and j < len(hashes) and depths[j] == 0 and levels[j] <= params,
                        f"Open or missing expression in {name}")
                pending.append(j)
            kind, *rest = row["content"]
            if kind in ("theorem", "definition"):
                rest = rest[1:]
            elif kind == "recursor":
                rest[1] = [rule[:2] for rule in rest[1]]
            records[name] = {
                **{k: row[k] for k in FIELDS - {"content", "type", "statement", "display"}},
                "kind": kind, "metadata": rest, "type": hashes[entries[0]],
                "values": [hashes[x] for x in entries[1:]],
            }
        used = set()
        while pending:
            i = pending.pop()
            if i not in used:
                used.add(i)
                pending.extend(operands(self.terms[i]))
        require(len(used) == len(hashes), "Unattached expression")
        return records

    def dependencies(self, row):
        """Resolve every syntactic edge including projections, rules and owners."""
        todo = list(roots(row))
        seen, deps = set(), set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            term = self.terms[i]
            if term[0] in ("constant", "project"):
                deps.add(tuple(term[1]))
            todo.extend(operands(term))
        content = row["content"]
        if content[0] == "inductive":
            deps.update(map(tuple, content[2]))
        if content[0] == "constructor":
            deps.add(tuple(content[1]))
        if content[0] == "recursor":
            deps.update(map(tuple, content[1]))
            deps.update(tuple(rule[0]) for rule in content[2])
        return deps


def inventories(stream, modules):
    """Read one module at a time in the independently expected import order."""
    it = iter(stream)
    seen = set()
    for expected in modules:
        head = json.loads(next(it, "null"))
        require(isinstance(head, dict) and set(head) == {"module", "imports", "count"}
                and head["module"] == expected and expected not in seen
                and isinstance(head["imports"], list)
                and all(isinstance(x, str) and x for x in head["imports"])
                and natural(head["count"]), f"Missing or wrong module {expected}")
        seen.add(expected)
        group = Inventory(expected, head["imports"], [], [])
        while len(group.declarations) < head["count"]:
            data = json.loads(next(it, "null"))
            require(isinstance(data, (dict, list)) and "module" not in data,
                    f"Truncated module {expected}")
            (group.terms if isinstance(data, list) else group.declarations).append(data)
        yield group
    require(next(it, None) is None, "Unexpected trailing records")
