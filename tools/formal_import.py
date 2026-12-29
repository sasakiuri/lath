"""Recover explicit, editable library manuscripts from a checked inventory.

This is a one-way reader. It never runs the compiler, executes an imported
command, fills in a theorem by its name or decides whether a proof passes.
"""

from collections import Counter
import json
import re

from tools.formal_declarations import operands, roots
from tools.formal_projects import require


RESERVED = set("""admit auto by do exact fun have if Lean let match show sorry
    instance strict implicit project Prop Type Sort higher max dependentMax in
    theorem define abbreviate type value end proof""".split())
FORBIDDEN = {"sorry", "admit", "sorryAx", "unsafeCast"}
BINDERS = {"Lean.BinderInfo.default": "", "Lean.BinderInfo.implicit": "implicit ",
           "Lean.BinderInfo.strictImplicit": "strict ", "Lean.BinderInfo.instImplicit": "instance "}
WORDS = {"refl": "reflexivity", "rfl": "reflexivity", "symm": "symmetry",
         "subst": "substitution", "funext": "functionExtensionality"}
LETTERS = dict(zip("αβγδεζηθικλμνξοπρστυφχψω",
                   "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu "
                   "xi omicron pi rho sigma tau upsilon phi chi psi omega".split(), strict=True))


def quoted(text):
    return json.dumps(text, ensure_ascii=False)


def external(parts):
    def component(v):
        if type(v) is int:
            return v >= 0
        return (isinstance(v, str) and re.fullmatch(r"[\w']+", v)
                and not v[0].isdigit() and v not in FORBIDDEN)
    require(parts and all(map(component, parts)), f"Unsupported name {parts}")
    return ".".join(map(str, parts))


def spelling(base):
    base = WORDS.get(base, base)
    plain = "".join(LETTERS.get(c.lower(), c) for c in str(base).replace("'", "_prime"))
    plain = re.sub("[^a-zA-Z0-9_]", "", plain).lstrip("_") or "term"
    return ("item" if plain[0].isdigit() else "") + plain


def fresh(base, taken, bound=()):
    key = spelling(base)
    result, index = key, 1
    while result in taken or result in bound or result in RESERVED:
        index += 1
        result = f"{key}_{index}"
    return result


def aliases(locals_, imports):
    result, allocated = {}, set()
    for group in (locals_, imports):
        for path in sorted(group, key=lambda p: (len(p), external(p))):
            base = spelling(path[-1])
            if len(path) > 1 and (base in allocated or str(path[-1]).startswith("_")):
                base = spelling(path[-2]) + "_" + base
            alias = fresh(base, allocated)
            allocated.add(alias)
            result[path] = alias
    return result


def universe(u):
    if u == 0:
        return "0"
    if u[0] == "param":
        require(len(u[1]) == 1 and re.fullmatch("[a-zA-Z][a-zA-Z0-9_]*", u[1][0])
                and u[1][0] not in RESERVED, "Unsupported universe parameter")
        return u[1][0]
    if u[0] == "succ":
        base = universe(u[1])
        if base.isdecimal():
            return str(int(base) + 1)
        return f"higher({base})"
    operator = {"max": "max", "imax": "dependentMax"}[u[0]]
    return f"{operator}({universe(u[1])}, {universe(u[2])})"


def levels(items):
    return "{" + ", ".join(map(universe, items)) + "}" if items else ""


def attributes(record):
    result = []
    content = record["content"]
    if content[0] == "definition":
        hints = content[2]
        result.append({"opaque": "opaque", "abbrev": "abbreviation"}.get(hints, f"unfolding {hints}"))
    if record["reducibility"] != "semireducible":
        result.append("reduction " + record["reducibility"])
    if record["protected"]:
        result.append("protected")
    if record["simp"]:
        result.append("simplify")
    if record["instance"] is not None:
        result.append("instance " + str(record["instance"]))
    return "".join(" " + item for item in result)


def surrounding(terms, entries):
    """Choose display names at one use. Binding is recomputed at *every* use."""
    contexts, occurrences = {}, Counter(entries)
    todo = [(root, ()) for root in reversed(entries)]
    while todo:
        i, stack = todo.pop()
        if i in contexts:
            continue
        contexts[i] = stack
        node = terms[i]
        children = operands(node)
        occurrences.update(children)
        for j in reversed(range(len(children))):
            body = node[0] in ("function", "forall", "let") and j == len(children) - 1
            name = node[1][-1] if body and node[1] else "x"
            todo.append((children[j], (name, *stack) if body else stack))
    return contexts, occurrences


def free_variables(node, variables):
    if node[0] == "bound":
        return {node[1]}
    children = operands(node)
    if node[0] in ("function", "forall", "let"):
        free = {k - 1 for k in variables[children[-1]] if k}
        children = children[:-1]
    else:
        free = set()
    for j in children:
        free.update(variables[j])
    return free


class Expressions:
    """Name repeated subexpressions as local mathematical abbreviations.

    An open term gets one formal argument for each free variable, outermost
    first. No internal offsets or references to another file appear in print.
    """

    def __init__(self, terms, entries, names):
        self.terms, self.names = terms, names
        self.taken = set(names.values())
        self.contexts, occurrences = surrounding(terms, entries)
        self.formals, self.short, self.lines = {}, {}, {}
        cost, depth, heads, frequency = {}, {}, {}, Counter()
        for i in sorted(self.contexts):
            node = terms[i]
            kind = node[0]
            children = operands(node)
            self.formals[i] = sorted(free_variables(node, self.formals), reverse=True)
            if kind == "constant":
                head = names[tuple(node[1])]
            elif kind == "apply":
                head = heads[node[1]]
            else:
                head = {"forall": "condition", "function": "map", "let": "step",
                        "project": "field"}.get(kind, "term")
            heads[i] = head
            cost[i] = 1 + sum(cost[j] for j in children)
            depth[i] = 1 + max((depth[j] for j in children), default=0)
            if children and (occurrences[i] > 1 or depth[i] > 9 or cost[i] > 25):
                base = head[:22]
                frequency[base] += 1
                name = fresh(f"{base}_{frequency[base]}", self.taken)
                self.taken.add(name)
                self.short[i] = name
                cost[i], depth[i] = 1, 1

        # DAG order and manuscript order can differ. A type abbreviation
        # may be printed before a lower-index term used only by the proof.
        # Reserve every abbreviation before choosing any local binder.
        for i, name in self.short.items():
            parameters = {}
            for k in self.formals[i]:
                parameters[k] = fresh(self.contexts[i][k], self.taken, parameters.values())
            body = self.expand(i, parameters)
            self.lines[i] = f"  abbreviate {name}{self.args(i, parameters)} = {body}"

    def args(self, i, bindings):
        return ("(" + ", ".join(bindings[k] for k in self.formals[i]) + ")"
                if self.formals[i] else "")

    def render(self, i, bindings):
        if i in self.short:
            return self.short[i] + self.args(i, bindings)
        return self.expand(i, bindings)

    def expand(self, i, bindings):
        node = self.terms[i]
        kind = node[0]
        if kind == "bound":
            return bindings[node[1]]
        if kind == "natural":
            return node[1]
        if kind == "string":
            # The manuscript lexer accepts single-line data with only
            # quoted double quotes and backslashes as escapes.
            require(all(ord(c) >= 32 and not 0xD800 <= ord(c) <= 0xDFFF for c in node[1]),
                    "Unsupported string literal")
            return quoted(node[1])
        if kind == "sort":
            if node[1] == 0:
                return "Prop"
            return "Type" if node[1] == ["succ", 0] else "Sort" + levels(node[1:])
        if kind == "constant":
            return self.names[tuple(node[1])] + levels(node[2])
        if kind == "apply":
            args = [self.render(node[2], bindings)]
            i = node[1]
            while self.terms[i][0] == "apply" and i not in self.short:
                args.append(self.render(self.terms[i][2], bindings))
                i = self.terms[i][1]
            head = self.render(i, bindings)
            if i not in self.short and self.terms[i][0] in ("function", "forall", "let"):
                head = f"({head})"
            return head + "(" + ", ".join(reversed(args)) + ")"
        if kind == "project":
            return f"project({self.names[tuple(node[1])]}, {node[2]}, {self.render(node[3], bindings)})"
        require(kind in ("forall", "function", "let"), f"Unsupported expression {kind}")
        require(len(node[1]) <= 1, "Compound binder name")
        original = external(node[1]) if node[1] else "_"
        label = fresh(original, self.taken, bindings.values())
        name = label + (" as " + quoted(original) if original != label else "")
        domain = self.render(node[3], bindings)
        nested = {k+1: value for k, value in bindings.items()}
        nested[0] = label
        body = self.render(node[-1], nested)
        if kind == "let":
            keyword = "have" if node[2] else "let"
            return f"{keyword} {name} : {domain} = {self.render(node[4], bindings)} in {body}"
        binder = f"({BINDERS[node[2]]}{name} : {domain})"
        return f"∀ {binder}, {body}" if kind == "forall" else f"{binder} ↦ {body}"

    def describe(self, i, keyword):
        # Emit an abbreviation once, before its first use. Keep evidence
        # that appears only in the proof out of the statement section.
        todo, needed = [i], set()
        while todo:
            j = todo.pop()
            if j not in needed:
                needed.add(j)
                todo.extend(operands(self.terms[j]))
        for j in sorted(needed):
            if j in self.lines:
                yield self.lines.pop(j)
        yield f"  {keyword} {self.render(i, {})}"


def families(local):
    """Recognize exactly one kernel family, constructor and recursor per group.

    All other declarations (projections, casesOn, recOn, and so on) still
    need their own complete bodies. Constructor types and recursor rules
    are checked again against the regenerated objects at both endpoints.
    """
    groups = {}
    for name, row in local.items():
        if row["content"][0] != "inductive":
            continue
        mk, rec = name + ("mk",), name + ("rec",)
        ctor, elim = local.get(mk), local.get(rec)
        params = row["parameters"]
        require(ctor and elim and ctor["parameters"] == params
                and row["content"][1] <= 256 and row["content"][2] == [list(mk)]
                and ctor["content"] == ["constructor", list(name), 0]
                and elim["content"][0] == "recursor" and len(elim["parameters"]) == 1 + len(params)
                and elim["parameters"][1:] == params
                and elim["content"][1] == [list(name)] and len(elim["content"][2]) == 1
                and elim["content"][2][0][0] == list(mk)
                and all(not r["unsafe"] and not r["partial"] and not attributes(r)
                        for r in (row, ctor, elim)), f"Unsupported family {name}")
        groups[name] = (name, mk, rec)
    return groups


def ordered(group):
    """Sort by actual declared references, with no forward proof references."""
    local = {tuple(row["name"]): row for row in group.declarations}
    groups = families(local)
    owner = {child: name for name, members in groups.items() for child in members[1:]}
    pending, imported, companions = {}, set(), set()
    for name, row in local.items():
        if name in owner:
            continue
        require(not row["unsafe"], f"Unsafe declaration {name}")
        deps = group.dependencies(row)
        if name in groups:
            _, mk, rec = groups[name]
            deps.update(group.dependencies(local[mk]))
            deps.update(group.dependencies(local[rec]))
            deps.difference_update(groups[name])
        else:
            require(row["content"][0] in ("theorem", "definition"), f"Unsupported declaration {name}")
        if row["partial"]:
            # A nonlogical evaluation helper can be stated as the same
            # equation using the kernel's total function for recursive calls.
            parent = local.get(name[:-1])
            require(name[-1] == "_unsafe_rec" and name in deps and parent
                    and not parent["partial"] and row["content"][0] == "definition"
                    and parent["content"][0] == "definition" and parent["type"] == row["type"]
                    and parent["parameters"] == row["parameters"], f"Partial declaration {name}")
            deps.remove(name)
            deps.add(name[:-1])
            companions.add(name)
        pending[name] = {owner.get(dep, dep) for dep in deps & local.keys()}
        imported.update(deps - local.keys())
    require(not any(ds & companions for ds in pending.values()), "Dependency on evaluation code")
    order = []
    while pending:
        ready = [name for name, deps in pending.items() if not deps]
        require(ready, "Cyclic declaration dependencies")
        for name in ready:
            order.extend(local[child] for child in groups.get(name, (name,)))
            del pending[name]
        for deps in pending.values():
            deps.difference_update(ready)
    return order, imported


def manuscript(group, *, supplied=()):
    """Recover closed terms, except for identified, separately supplied proofs.

    Each such theorem becomes a named external obligation. The surrounding
    build must still supply its entire proof before the consuming declarations.
    """
    group.inspect()
    declarations, imported = ordered(group)
    local = [tuple(r["name"]) for r in declarations]
    provided = {tuple(row["name"]) for row in declarations
                if row["display"] in supplied and row["content"][0] == "theorem"}
    require(len(provided) == len(supplied) and (not provided or len(provided) < len(local)),
            "Missing or invalid supplied theorem")
    if provided:
        declarations = [row for row in declarations if tuple(row["name"]) not in provided]
        used = set().union(*(group.dependencies(r) for r in declarations))
        imported.intersection_update(used)
        imported.update(provided)
    names = aliases(set(local) - provided, imported)
    require(group.imports[:2] == ["Init", "Init"] and len(group.imports) > 2, "Unsupported prelude")
    for name in [group.module, *group.imports[2:]]:
        require(all(re.fullmatch("[a-zA-Z][a-zA-Z0-9_]*", part) and part not in FORBIDDEN
                    for part in name.split(".")), f"Invalid module name {name}")
    require(group.module not in group.imports, "Self import")
    lines = ["module " + group.module]
    lines.extend("import " + n for n in group.imports[2:])
    if not declarations:
        return "\n".join([*lines, "imports only", ""])
    lines.append("explicit arguments")
    if imported:
        lines.append("")
    for path in sorted(imported, key=external):
        lines.append(f"use {quoted(external(path))} as {names[path]}")
    by_name = {tuple(row["name"]): row for row in declarations}
    for row in declarations:
        key = tuple(row["name"])
        tag = row["content"][0]
        if tag in ("constructor", "recursor"):
            continue
        parameters = levels([["param", p] for p in row["parameters"]])
        theorem = row["content"][0] == "theorem"
        kind = "theorem" if theorem else "define"
        lines.append("")
        lines.extend("-- " + line.rstrip() for line in row["statement"].splitlines() if line.strip())
        if tag == "inductive":
            ctor, recursor = key + ("mk",), key + ("rec",)
            lines.append(f"family {names[key]} as {quoted(external(key))}{parameters} "
                         f"parameters {row['content'][1]}")
            ty, signature = row["type"], by_name[ctor]["type"]
            rendered = Expressions(group.terms, (ty, signature), names)
            lines.extend(rendered.describe(ty, "type"))
            lines.append(f"  constructor {names[ctor]}")
            lines.extend(rendered.describe(signature, "type"))
            lines.append(f"  recursor {names[recursor]}")
            lines.append("end")
            continue
        references = names
        if row["partial"]:
            lines.append("-- Evaluation companion. Recursive calls use the total definition.")
            references = {**names, key: names[key[:-1]]}
        lines.append(f"{kind} {names[key]} as {quoted(external(key))}{parameters}{attributes(row)}")
        ty, val = roots(row)
        rendered = Expressions(group.terms, (ty, val), references)
        lines.extend(rendered.describe(ty, "show" if theorem else "type"))
        if theorem:
            lines.append("proof")
        lines.extend(rendered.describe(val, "by" if theorem else "value"))
        lines.append("end")
    return "\n".join(lines) + "\n"
