"""Public typing, scope and obligation judgments over MIR v2 source graphs.

A bounded specification exercise. No statement, proof or dependency here can
receive a kernel verdict. See docs/specification/scope.md.
"""

from collections import defaultdict
from dataclasses import dataclass, field

from tools.spec_mir import export
from tools.substitution import alpha_key, substitute


class Rejection(Exception):
    def __init__(self, node, code, **details):
        self.node = node
        self.code = code
        self.details = details


def require(test, node, code):
    if not test:
        raise Rejection(node, code)


def same(actual, expected, node, code="proof.reason_type_mismatch"):
    if alpha_key(actual) != alpha_key(expected):
        raise Rejection(node, code, expected=expected, actual=actual)


def prop(op, *args):
    return (op, "Prop", *args)


def successor(value):
    return ("+", value[1], value, ("number", value[1], "1"))


def variable(binder):
    return ("reference", binder["type"], binder["id"])


def mentions(term, identity):
    if not isinstance(term, tuple):
        return False
    if term[0] == "reference":
        return term[2] == identity
    return any(mentions(child, identity) for child in term[2:])


@dataclass
class Context:
    facts: dict = field(default_factory=dict)
    choices: dict = field(default_factory=dict)
    arbitrary: set = field(default_factory=set)

    def branch(self):
        return Context(self.facts.copy(), self.choices.copy(), self.arbitrary.copy())


class _Judgments:
    def __init__(self, graph):
        self.graph = graph
        self.syntax = {n["id"]: n for n in graph["syntax"]}
        self.nodes = {n["id"]: n for n in graph["nodes"]}
        self.edges = defaultdict(list)
        for edge in graph["edges"]:
            self.edges[edge["from"], edge["role"]].append(edge["to"])
        self.definitions = {}
        self.results = {}
        self.closed_claims = {}
        self.obligations = []
        self.diagnostics = []

    def targets(self, node, role):
        return [self.nodes[key] for key in self.edges[node["id"], role]]

    def one(self, node, role):
        values = self.targets(node, role)
        require(len(values) == 1, node, "scope.missing_" + role)
        return values[0]

    def term(self, expr):
        op, typ = expr["op"], expr["type"]
        if op == "reference":
            return op, typ, expr["ref"]
        if op == "number":
            return op, typ, expr["value"]
        args = [self.term(self.nodes[child]) for child in expr["args"]]
        if op == "annotate":
            return args[0]
        if "binder" in expr:
            binder = self.nodes[expr["binder"]]
            return op, typ, binder["id"], binder["type"], args[0]
        return op, typ, *args

    def reduce(self, term, depth=0):
        """Use only declared bodies, composition and membership reductions."""
        if not isinstance(term, tuple):
            return term
        self.work -= 1
        require(self.work >= 0 and depth < 96, self.owner, "scope.limit")
        op, typ, *args = term
        if op == "reference" and args[0] in self.definitions:
            parameter, body = self.definitions[args[0]]
            if parameter is None:
                return self.reduce(body, depth + 1)
        args = [self.reduce(arg, depth + 1) for arg in args]
        if op in {"apply", "∈"}:
            function, value = args if op == "apply" else args[::-1]
            if function[0] == "reference" and function[2] in self.definitions:
                parameter, body = self.definitions[function[2]]
                return self.reduce(substitute(body, {parameter: value}), depth + 1)
            if op == "apply" and function[0] == "∘":
                outer, inner = function[2:]
                middle = inner[1].split(" → ")[1]
                return self.reduce(("apply", typ, outer, ("apply", middle, inner, value)), depth + 1)
            if op == "∈" and function[0] in {"∩", "∪"}:
                connective = "∧" if function[0] == "∩" else "∨"
                return prop(connective, *(self.reduce(prop("∈", value, s), depth + 1)
                                          for s in function[2:]))
        return op, typ, *args

    def expression(self, node, context):
        return self.reduce(substitute(self.term(node), context.choices))

    def fact(self, use, context, *, written=False):
        key = self.one(use, "refers")["id"]
        require(key in context.facts, use, "proof.missing_premise")
        term = context.facts[key]
        return term if written else self.reduce(term)

    def logic(self, reason, context, goal):
        text = reason["value"]
        uses = self.targets(reason, "uses")
        facts = [self.fact(use, context) for use in uses]
        first = facts[0]
        if text.startswith("inclusion "):
            # Reduction can turn membership in a union, intersection or
            # named set into an arbitrary formula. Preserve its subject.
            member = self.fact(uses[1], context, written=True)
            require(first[0] == "⊆", reason, "proof.inclusion")
            if member[0] != "∈" or member[3] != first[2]:
                member = facts[1]
            require(member[0] == "∈", reason, "proof.inclusion")
            same(member[3], first[2], reason, "proof.inclusion")
            return self.reduce(prop("∈", member[2], first[3]))
        if text.startswith("specialization "):
            argument = self.expression(self.one(reason, "expression"), context)
            require(first[0] == "∀" and first[3] == argument[1], reason, "proof.specialization")
            return self.reduce(substitute(first[4], {first[2]: argument}))
        if text.startswith("implication "):
            require(first[0] == "→", reason, "proof.implication")
            same(facts[1], first[2], reason, "proof.implication")
            return first[3]
        if text.startswith("contradiction "):
            same(first, prop("¬", facts[1]), reason, "proof.negation")
            return prop("⊥")
        if text.startswith("conjunction "):
            return prop("∧", *facts)
        if text.startswith(("first conjunct ", "second conjunct ")):
            require(first[0] == "∧", reason, "proof.conjunct")
            return first[2 if text.startswith("first ") else 3]
        if text.startswith(("forward direction ", "backward direction ")):
            require(first[0] == "↔", reason, "proof.equivalence")
            return prop("→", *(first[2:] if text.startswith("forward ") else first[2:][::-1]))
        require(text.startswith("falsity ") and first == prop("⊥"), reason, "proof.falsity")
        return goal

    def reason(self, step, goal, context):
        reason = self.one(step, "reason")
        text, form = reason["value"], reason["form"]
        if form == "unfinished":
            self.obligations.append({
                "step": step["id"], "name": text, "goal": goal,
                "context": [b["id"] for b in self.targets(step, "context")],
                "premises": context.facts.copy(),
            })
            raise Rejection(reason, "proof.hole")
        if form == "logic":
            same(self.logic(reason, context, goal), goal, reason)
        elif form == "application":
            uses = self.targets(reason, "uses")
            require(len(uses) == 1 and text == uses[0]["name"], reason, "proof.unsupported")
            same(self.fact(uses[0], context), goal, reason)
        elif text == "reflexivity":
            require(goal[0] in {"=", "≤"}, reason, "proof.reflexivity")
            same(goal[2], goal[3], reason, "proof.reflexivity")
        elif text == "adding one":
            require(goal[0] == "<", reason, "proof.adding_one")
            same(successor(goal[2]), goal[3], reason, "proof.adding_one")
        elif text == "nonnegativity of natural numbers":
            require(goal[:3] == ("≤", "Prop", ("number", "ℕ", "0")), reason, "proof.natural")
        elif text == "monotonicity of the successor":
            require(any(f[0] == "≤" and f[2][1] == "ℕ" and
                        prop("≤", successor(f[2]), successor(f[3])) == goal
                        for key, fact in context.facts.items() if self.nodes[key]["kind"] == "binder"
                        for f in [self.reduce(fact)]),
                    reason, "proof.successor")
        else:
            raise Rejection(reason, "proof.unsupported")

    def chain(self, step, goal, context):
        start = previous = None
        op = "="
        for link in self.targets(step, "step"):
            left = self.expression(self.one(link, "left"), context)
            right = self.expression(self.one(link, "right"), context)
            require(bool(self.targets(link, "structure")), link, "type.comparison")
            if previous is None:
                start = left
            else:
                same(left, previous, link, "proof.chain_gap")
            self.reason(link, prop(link["op"], left, right), context)
            previous = right
            if link["op"] == "<" or op == "=":
                op = link["op"]
        same(prop(op, start, previous), goal, step, "proof.chain_goal")

    def branches(self, step, goal, context):
        form = step["form"]
        first, second = self.targets(step, "branch")
        left, right = context.branch(), context.branch()
        if form == "parts":
            require(goal[0] == "∧", step, "proof.parts")
            goals = goal[2:]
        elif form == "directions":
            require(goal[0] == "↔", step, "proof.directions")
            goals = prop("→", *goal[2:]), prop("→", *goal[2:][::-1])
        elif form == "cases":
            premise = self.fact(self.one(step, "uses"), context, written=True)
            if premise[0] == "∈" and premise[3][0] == "∪":
                premise = prop("∨", *(prop("∈", premise[2], s) for s in premise[3][2:]))
            elif premise[0] != "∨":
                premise = self.reduce(premise)
            finish = self.syntax[step["origin"]]
            cases = self.syntax[finish["children"][0]]
            labels = self.syntax[cases["children"][-1]]
            strict = self.syntax[labels["children"][0]]["kind"] == "strict"
            require(premise[0] == ("≤" if strict else "∨"), step, "proof.cases")
            a, b = premise[2:]
            left.facts[self.one(first, "binds")["id"]] = prop("<", a, b) if strict else a
            right.facts[self.one(second, "binds")["id"]] = prop("=", a, b) if strict else b
            goals = goal, goal
        else:
            target = self.one(self.one(step, "uses"), "refers")
            key = target["id"]
            require(target["type"] == "ℕ" and key in context.arbitrary, step, "proof.induction")
            require(not any(mentions(t, key) for t in [*context.facts.values(), *context.choices.values()]),
                    step, "proof.dependent_induction")
            left.arbitrary.remove(key)
            right.arbitrary.remove(key)
            predecessor, prior = self.targets(second, "binds")
            k = variable(predecessor)
            right.facts[prior["id"]] = substitute(goal, {key: k})
            goals = substitute(goal, {key: ("number", "ℕ", "0")}), substitute(goal, {key: successor(k)})
        self.proof(first, goals[0], left)
        self.proof(second, goals[1], right)

    def proof(self, owner, goal, context):
        for step in self.targets(owner, "step"):
            form = step["form"]
            binders = self.targets(step, "binds")
            if form == "take" and goal[0] == "⊆":
                x = variable(self.one(step, "binds"))
                goal = self.reduce(prop("→", prop("∈", x, goal[2]), prop("∈", x, goal[3])))
            elif form in {"take", "choose"}:
                require(goal[0] == ("∀" if form == "take" else "∃") and
                        step["status"] == "unchecked", step, "proof.quantifier")
                binder = self.one(step, "instantiates")
                key = binder["id"]
                require(key == goal[2], step, "proof.quantifier")
                if form == "choose":
                    value = self.expression(self.one(step, "witness"), context)
                    require(value[1] == goal[3], step, "type.witness")
                    context.choices[key] = value
                    goal = self.reduce(substitute(goal[4], {key: value}))
                else:
                    context.arbitrary.add(key)
                    goal = goal[4]
            elif form == "obtain":
                fact = self.fact(self.one(step, "uses"), context, written=True)
                require(fact[0] == "∃", step, "proof.obtain")
                witness, evidence = binders
                require(witness["type"] == fact[3], step, "type.witness")
                context.facts[evidence["id"]] = substitute(fact[4], {fact[2]: variable(witness)})
            elif form in {"assume", "have"}:
                binder, = binders
                written = substitute(self.term(self.one(binder, "proposition")), context.choices)
                statement = self.reduce(written)
                if form == "assume":
                    require(goal[0] in {"→", "¬"}, step, "proof.assumption")
                    same(statement, goal[2], step, "proof.assumption")
                    goal = goal[3] if goal[0] == "→" else prop("⊥")
                elif self.targets(step, "step"):
                    self.proof(step, statement, context.branch())
                else:
                    self.reason(step, statement, context)
                context.facts[binder["id"]] = written
            elif form == "contradiction":
                context.facts[binders[0]["id"]] = prop("¬", goal)
                goal = prop("⊥")
            elif form == "prove":
                require(goal[0] == "∨", step, "proof.disjunction")
                goal = goal[2 if step["side"] == "left" else 3]
            elif form == "chain":
                return self.chain(step, goal, context)
            elif form in {"induction", "cases", "parts", "directions"}:
                return self.branches(step, goal, context)
            elif form == "by":
                return self.reason(step, goal, context)
            else:
                raise Rejection(step, "proof.unsupported")
        raise Rejection(owner, "proof.incomplete")

    def inventory(self, decl):
        prefix = decl["origin"] + "/"
        return [r for r in self.nodes.values() if r.get("origin", "").startswith(prefix)]

    def verify_inputs(self, decl, rows, result):
        require(decl["status"] != "invalid", decl, "scope.duplicate")
        holes = set()
        for row in rows:
            kind, status = row["kind"], row.get("status")
            if kind == "step" and row["form"] in {"take", "choose"}:
                require(status != "invalid", row, "scope.capture")
            if kind == "step" and row["form"] == "induction":
                use = self.one(row, "uses")
                require(use["status"] == "bound", use, "scope.unbound")
                require(self.one(use, "refers")["type"] == "ℕ", row, "proof.induction")
            if kind == "binder":
                require(status != "invalid", row, "scope.capture")
                require(status == "resolved", row, "scope.unknown_binder")
            if kind == "expression" and status != "resolved":
                raise Rejection(row, {"invalid": "type.mismatch", "unknown": "scope.unbound",
                                      "ambiguous": "type.ambiguous"}[status],
                                operation=row["op"], value=row.get("value"))
            if kind == "use":
                require(status == "bound", row, "scope.unbound")
            if kind == "reason" and status == "open" and row["value"].startswith("?"):
                require(row["value"] not in holes, row, "proof.duplicate_hole")
                holes.add(row["value"])
            for target in self.targets(row, "refers"):
                if target["kind"] != "declaration":
                    continue
                dependency = self.results[target["id"]]
                result["dependencies"].update([target["name"], *dependency["dependencies"]])
                result["axioms"].update(dependency["axioms"])
                code = {"conjecture": "proof.conjecture", "incomplete": "proof.incomplete_dependency",
                        "rejected": "proof.rejected_dependency"}.get(dependency["state"])
                if code:
                    raise Rejection(row, code, dependency=target["name"])

    def declaration(self, decl, approved):
        self.work, self.owner = 4096, decl
        key, form = decl["id"], decl["form"]
        result = {"name": decl["name"], "id": key, "form": form, "state": "pending",
                  "dependencies": set(), "axioms": set()}
        try:
            self.verify_inputs(decl, self.inventory(decl), result)
            bindings = self.targets(decl, "binds")
            if form == "definition":
                body = self.term(self.one(decl, "body"))
                self.definitions[key] = (bindings[0]["id"] if bindings else None, body)
            elif form == "conjecture":
                result["state"] = "conjecture"
            else:
                written = self.term(self.one(decl, "conclusion"))
                goal = self.reduce(written)
                if form == "axiom":
                    result["axioms"].add(decl["name"])
                    require((self.graph["revision"], decl["name"]) in approved, decl, "axiom.unapproved")
                    result["state"] = "axiom"
                else:
                    context = Context(facts=self.closed_claims.copy())
                    for binder in bindings:
                        if binder["role"] == "premise":
                            context.facts[binder["id"]] = self.term(self.one(binder, "proposition"))
                    self.proof(decl, goal, context)
                    if result["axioms"]:
                        result["state"] = "conditional_pending"
                if not bindings:
                    self.closed_claims[key] = written
        except Rejection as error:
            result["state"] = ("incomplete" if error.code in {
                "proof.hole", "proof.incomplete_dependency", "proof.unsupported", "scope.limit"
            } else "rejected")
            self.issue(error.node, error.code, **error.details)
        self.results[key] = result

    def issue(self, node, code, **details):
        span = self.syntax[node["origin"]]["span"] if node else self.graph["syntax"][0]["span"]
        self.diagnostics.append({"code": code, "span": span, **details})

    def baseline(self):
        """Freeze ordered source tokens outside proof blocks, excluding trivia."""
        def written(syntax):
            if syntax["kind"] == "proof":
                return ()
            if syntax["children"]:
                return tuple(written(self.syntax[k]) for k in syntax["children"])
            if syntax["kind"] == "NL":
                return ()
            return self.text[tuple(syntax["span"])]

        self.text = {tuple(t["span"]): t["text"] for t in self.graph["tokens"]}
        return tuple(written(self.syntax[n["origin"].rsplit("/", 1)[0] if n["kind"] == "declaration"
                                         else n["origin"]])
                     for n in self.nodes.values() if n["kind"] in {"declaration", "module"})


def check(source: str, *, against: str | None = None, approved_axioms=frozenset()):
    """Evaluate source fixtures. No state in this report grants verification."""
    graph = export(source)
    run = _Judgments(graph)
    for error in graph["errors"]:
        run.issue(None, error)
    if against is not None:
        baseline = _Judgments(export(against))
        if baseline.graph["errors"] or baseline.baseline() != run.baseline():
            run.issue(None, "claim.changed")
    for node in run.nodes.values():
        if node["kind"] == "declaration":
            run.declaration(node, approved_axioms)
        if node["kind"] == "paper" and node["form"] == "reference" and node["status"] != "bound":
            run.issue(node, "document.unresolved")
    declarations = [
        {**r, "dependencies": sorted(r["dependencies"]), "axioms": sorted(r["axioms"])}
        for r in run.results.values()
    ]
    return {"revision": graph["revision"], "verified": False, "declarations": declarations,
            "obligations": run.obligations, "diagnostics": run.diagnostics}
