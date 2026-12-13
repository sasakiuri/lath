"""Versioned high-level mathematical IR for the two supported source languages."""

import re
from dataclasses import dataclass, field

from .check import analyze, branches
from .model import Claim, Document, ParseError, Relation, Step, Theorem
from .rules import DEFAULT_BUDGET, substitute
from .terms import Expr, expr


def syntax_expr(node: Expr) -> dict:
    """Project the arithmetic AST for cross-implementation comparisons, before binding."""
    result = {"op": node.op}
    if node.value:
        result["value"] = node.value
    if node.args:
        result["args"] = [syntax_expr(arg) for arg in node.args]
    return result


@dataclass
class _Scope:
    domain: str
    names: dict[str, dict] = field(default_factory=dict)

    def bind(self, name: str, key: str, line: int, typ: str | dict) -> dict:
        if name in self.names:
            raise ParseError(line, name, "a fresh binder")
        entry = {"id": key, "name": name, "line": line, "type": typ}
        self.names[name] = entry
        return entry

    def term(self, text: str, line: int) -> dict:
        def visit(node: Expr, domain: str) -> dict:
            op = node.op
            if op == "name":
                binder = self.names.get(node.value)
                if binder is None or binder["type"] != domain:
                    raise ParseError(line, node.value, f"a bound {domain} variable")
                return {"op": "bound", "ref": binder["id"], "type": domain}
            if op == "number":
                return {"op": op, "value": node.value, "type": domain}
            if op == "cast":
                return {"op": op, "type": "ℝ", "args": [visit(node.args[0], "ℕ")]}
            if op == "call":
                # unfold() in analyze validates all global definition references.
                if node.value in self.names:
                    raise ParseError(line, node.value, "an unshadowed function")
                return {
                    "op": op,
                    "ref": node.value,
                    "type": "ℝ",
                    "args": [visit(node.args[0], "ℝ")],
                }
            left, right = node.args
            return {
                "op": op,
                "type": domain,
                "args": [visit(left, domain), visit(right, "ℕ" if op == "^" else domain)],
            }

        return visit(expr(text), self.domain)

    def relation(self, value: Relation | str, line: int) -> dict:
        # The local analyzer currently returns canonical Relation strings in traces.
        if isinstance(value, str):
            value = Relation(*re.split(r" ([=≤<]) ", value))
        return {
            "op": value.op,
            "type": "Prop",
            "left": self.term(value.left, line),
            "right": self.term(value.right, line),
        }

    def context(self, claim: Claim, owner: str, inherited: Claim | None = None) -> dict:
        """Bind the new parameters and hypotheses in declaration order."""
        p = len(inherited.variables) if inherited else 0
        h = len(inherited.assumptions) if inherited else 0
        parameters = [
            self.bind(name, f"{owner}.p{i}", claim.variables_line, self.domain)
            for i, name in enumerate(claim.variables[p:], 1)
        ]
        assumptions = [
            self.bind(name, f"{owner}.h{i}", line, self.relation(rel, line))
            for i, ((name, rel), line) in enumerate(
                zip(claim.assumptions[h:], claim.assumption_lines[h:], strict=True), 1
            )
        ]
        return {"parameters": parameters, "assumptions": assumptions}


def _statement(claim: Claim, owner: str) -> dict:
    scope = _Scope(claim.domain)
    result = scope.context(claim, owner)
    result["quantifiers"] = [
        {"op": op, **scope.bind(name, f"{owner}.q{i}", claim.goal_line, claim.domain)}
        for i, (op, name) in enumerate(claim.quantifiers, 1)
    ]
    result["goal"] = scope.relation(claim.goal, claim.goal_line)
    result["goalLine"] = claim.goal_line
    return result


def alpha_equivalent(left: Claim, right: Claim) -> bool:
    """Compare bound propositions modulo renaming. Never used for the edit guard."""

    def key(claim: Claim):
        statement = _statement(claim, "")
        return (
            claim.domain,
            [p["type"] for p in statement["parameters"]],
            [h["type"] for h in statement["assumptions"]],
            [(q["op"], q["type"]) for q in statement["quantifiers"]],
            statement["goal"],
        )

    return key(left) == key(right)


def _inferences(trace: list[dict], scope: _Scope, line: int) -> list[dict]:
    result = []
    current = scope
    for item in reversed(trace):
        goal = current.relation(item["goal"], line)
        bindings = {k: current.term(v, line) for k, v in item.get("bindings", {}).items()}
        premises = [current.relation(p, line) for p in item["premises"]]
        current = scope
        # In postorder, congruence of squares immediately follows the proof of
        # its second premise (the literal exponent equality, always over ℕ).
        if item["rule"] == "congr" and goal["left"]["op"] == "^":
            current = _Scope("ℕ")
            premises[-1] = current.relation(item["premises"][-1], line)
        result.append(
            {**item, "line": line, "goal": goal, "premises": premises, "bindings": bindings}
        )
    return result[::-1]


def _step(step: Step, context: dict, scope: _Scope, owner: str) -> dict:
    line = step.line
    result = {
        "id": f"{owner}.{context['step']}",
        "line": line,
        "goal": scope.relation(context["goal"], line),
        "reason": step.reason,
    }
    if step.method:
        result["method"] = step.method
    if "writtenGoal" in context:
        result["writtenGoal"] = scope.relation(step.goal, line)
    if step.premise:
        result["premiseLine"] = step.premise_line or line
        result["premise"] = scope.relation(step.premise, result["premiseLine"])

    if "completion" in context:
        completion = context["completion"]
        result["search"] = {k: completion[k] for k in ("status", "work", "budget", "failure")}
        trace = completion["inferences"]
        term = completion["term"]
    else:
        trace = context.get("inferences", [])
        term = step.reason
    if term and not term.startswith("?") and term not in {"sorry", "admit"}:
        # Only local lexical references. The term itself remains Lean source.
        result["term"] = term
        result["refs"] = [
            scope.names[token]["id"]
            for token in re.findall(r"[A-Za-z][A-Za-z0-9_.]*", term)
            if token in scope.names
        ]
    result["inferences"] = _inferences(trace, scope, line)
    return result


def _proof(theorem: Theorem, statement: dict, analysis: dict) -> dict:
    claim, split = theorem.claim, theorem.split
    names = {b["name"]: b for k in ("parameters", "assumptions") for b in statement[k]}
    scope = _Scope(claim.domain, names)
    witnesses = {}
    proof = {"actions": [], "branches": []}
    for action, binder in zip(theorem.actions, statement["quantifiers"], strict=True):
        entry = {"kind": action.kind, "ref": binder["id"], "line": action.line}
        if action.kind == "take":
            names[binder["name"]] = binder
        else:
            entry["witness"] = scope.term(action.term, action.line)
            witnesses[binder["name"]] = action.term
        proof["actions"].append(entry)

    if split:
        proof["split"] = {"kind": split.kind, "ref": names[split.target]["id"], "line": split.line}
        if split.kind == "induction":
            del names[split.target]

    for label, offset, local in branches(theorem):
        branch_scope = _Scope(claim.domain, names.copy())
        branch = branch_scope.context(local.claim, f"{claim.name}.{label}", claim)
        if label:
            branch["label"] = label
        goal = substitute(local.claim.goal, witnesses)
        branch["goal"] = branch_scope.relation(goal, local.claim.goal_line)
        branch["steps"] = [
            _step(step, analysis["steps"][i], branch_scope, claim.name)
            for i, step in enumerate(local.steps, offset)
        ]
        proof["branches"].append(branch)
    return proof


def export(doc: Document, source: str, *, budget: int = DEFAULT_BUDGET) -> dict:
    """Project a parsed document and its local analysis. Does not invoke Lean."""
    report = analyze(doc, source, budget=budget)
    for issue in report["diagnostics"]:
        if issue["code"].startswith(("scope.", "proof.quantifier", "type.")):
            location = issue["source"]
            raise ParseError(location["line"], location["text"], str(issue["expected"]))

    declarations = []
    functions = set()
    for definition in doc.definitions:
        name, line = definition.name, definition.line
        functions.add(name)
        if definition.parameter in functions:
            raise ParseError(line, definition.parameter, "a parameter distinct from definitions")
        scope = _Scope("ℝ")
        parameter = scope.bind(definition.parameter, f"{name}.p1", line, "ℝ")
        declarations.append(
            {
                "kind": "definition",
                "id": name,
                "line": line,
                "parameter": parameter,
                "body": scope.term(definition.body, line),
            }
        )

    for theorem, analysis in zip(doc, report["declarations"], strict=True):
        name = theorem.claim.name
        if theorem.split and functions.intersection(theorem.split.names):
            raise ParseError(theorem.split.line, str(theorem.split.names), "fresh branch names")
        statement = _statement(theorem.claim, name)
        declarations.append(
            {
                "kind": "theorem",
                "id": name,
                "line": theorem.line,
                "statement": statement,
                "proof": _proof(theorem, statement, analysis),
                "dependencies": analysis["dependencies"],
                "localChecksPassed": analysis["localChecksPassed"],
            }
        )

    return {
        "format": "lath.mir",
        "version": 1,
        "revision": report["revision"],
        "verified": False,
        "declarations": declarations,
        "diagnostics": report["diagnostics"],
        "obligations": [
            {
                "ref": f"{hole['declaration']}.{hole['step']}",
                "line": hole["line"],
                "status": hole["completion"]["status"] if "completion" in hole else "hole",
            }
            for hole in report["obligations"]
        ],
    }
