"""Executable v2 manuscript graph specification over the public v1 grammar.

This development view records source choices. It has no kernel, trust-policy,
proof-completion or certification path. See docs/specification/mir.md.
"""

import hashlib
import json
from collections import Counter

from tools.spec_catalog import ALIASES, PREVIEW_SIGNATURES as SIGNATURES
from tools.spec_mir_expr import EXPRESSIONS, lower
from tools.specification import GRAMMAR, parse, tokens


def _all(node, kind):
    return [c for c in node.children if c.kind == kind]


def _one(node, kind):
    return next((c for c in node.children if c.kind == kind), None)


def _words(node):
    if not node.children:
        return node.text
    sep = "" if node.kind in {"reference", "qualified", "component"} else " "
    return sep.join(_words(child) for child in node.children if child.kind != "NL")


def _name(decl):
    if decl.kind == "definition":
        return decl.children[1].text
    return _words(_one(decl, "statement").children[0])


def _anchor(node, index):
    """Do not renumber declarations when a paper section or sibling moves."""
    if node.kind == "libraryClaim":
        return "decl:" + node.children[1].text
    if node.kind == "item":
        item = node.children[0]
        if item.kind == "declaration":
            return "decl:" + _name(item.children[-1])
        if item.kind == "display":
            return "display:" + item.children[1].text
    return str(index)


def _syntax(root):
    syntax, origins = [], {}

    def visit(node, key):
        origins[id(node)] = key
        children = []
        syntax.append({"id": key, "kind": node.kind, "span": [node.start, node.end],
                       "children": children})
        counts = Counter()
        for i, child in enumerate(node.children):
            anchor = _anchor(child, i)
            counts[anchor] += 1
            if counts[anchor] > 1:
                anchor += "#" + str(counts[anchor])
            children.append(f"{key}/{anchor}")
            visit(child, children[-1])

    visit(root, "syntax")
    return syntax, origins


class _Graph:
    def __init__(self, root):
        self.syntax, self.origins = _syntax(root)
        self.nodes = {}
        self.edges = []
        self.anchors = {}
        self.closed_claims = {}
        self.links = []

    def origin(self, node):
        return self.origins[id(node)]

    def edge(self, source, role, target):
        self.edges.append({"from": source, "role": role, "to": target})

    def add(self, row):
        key = row["id"]
        if key in self.nodes:
            raise ValueError(f"Duplicate mathematical identity {key}")
        self.nodes[key] = row
        self.edge(key, "origin", row["origin"])
        return key

    def record(self, node, kind, **fields):
        origin = self.origin(node)
        return self.add({"id": kind + ":" + origin, "kind": kind, "origin": origin, **fields})

    def expr(self, node, scope, expected=None):
        rows = lower(node, scope, self.origin, expected)
        for row in rows:
            key = self.add(row)
            for arg in row.get("args", ()):
                self.edge(key, "operand", arg)
            if "binder" in row:
                self.edge(key, "binds", row["binder"])
            if "ref" in row:
                self.edge(key, "refers", row["ref"])
            if "signature" in row:
                self.structure(key, row["signature"])
        return rows[-1]["id"]

    def structure(self, key, signature):
        # Structural IDs are independent of catalog iteration order.
        choice = "signature:" + "/".join(signature)
        if choice not in self.nodes:
            self.nodes[choice] = {"kind": "structure", "id": choice, "signature": signature}
        self.edge(key, "structure", choice)

    def bind(self, owner, scope, token, role, typ, proposition=None):
        name = token.text
        status = "invalid" if name in scope else "resolved" if typ else "unknown"
        key = self.record(token, "binder", name=name, role=role, type=typ, status=status)
        self.edge(owner, "binds", key)
        if proposition:
            self.edge(key, "proposition", proposition)
            self.nodes[key]["proposition"] = proposition
        scope[name] = (key, typ if status == "resolved" else None)
        return key

    def reference(self, owner, node, scope):
        name = _words(node)
        ref = self.record(node, "use", name=name, status="bound" if name in scope else "unknown")
        self.edge(owner, "uses", ref)
        if name in scope:
            self.edge(ref, "refers", scope[name][0])

    def definition(self, decl, body, scope):
        parameter, value = _one(body, "parameter"), _one(body, "value")
        if parameter:
            domain = _words(_one(parameter, "domain"))
            self.bind(decl, scope, parameter.children[1], "parameter", domain)
            result = _words(value.children[1]) if len(value.children) == 4 else domain
            typ = f"{domain} → {result}"
            expression = value.children[-1]
        else:
            domain = _words(_one(body, "domain"))
            expression = _one(body, "formula")
            if expression:
                self.bind(decl, scope, body.children[5], "set_element", domain)
                typ, result = f"Set {domain}", "Prop"
            else:
                expression = _one(body, "term")
                typ = result = domain
        self.edge(decl, "body", self.expr(expression, scope, result))
        return typ

    def statement(self, decl, statement, scope):
        for binding in _all(statement, "binding"):
            typ = _words(binding.children[-2].children[1])
            names = [binding.children[1], *(part.children[1] for part in _all(binding, "moreName"))]
            for name in names:
                key = self.bind(decl, scope, name, "parameter", typ)
                if binding.children[0].text == "implicit":
                    self.nodes[key]["implicit"] = True
        for premise in _all(statement, "premise"):
            prop = self.expr(_one(premise, "formula"), scope, "Prop")
            self.bind(decl, scope, premise.children[1], "premise", "Proof", prop)
        goal = self.expr(_one(statement, "formula"), scope, "Prop")
        self.edge(decl, "conclusion", goal)
        return goal

    def declaration(self, node, outer, visibility):
        name = _name(node)
        form = "definition" if node.kind == "definition" else _words(node.children[0])
        key = self.record(node, "declaration", form=form, name=name, visibility=visibility,
                          status="invalid" if name in outer else "unchecked")
        scope = outer.copy()
        if form == "definition":
            typ = self.definition(key, _one(node, "body"), scope)
        else:
            typ = "Proof" if form != "conjecture" else None
            statement = _one(node, "statement")
            goal = self.statement(key, statement, scope)
            if form != "conjecture" and not (_one(statement, "binding") or _one(statement, "premise")):
                self.closed_claims[key] = goal
            proof = _one(node, "proof")
            if proof:
                self.proof(proof, scope, key, goal)
        self.nodes[key]["type"] = typ
        outer[name] = (key, typ if self.nodes[key]["status"] != "invalid" else None)
        self.anchors.setdefault(name, []).append(key)

    def step(self, node, form, owner, scope):
        step = self.record(node, "step", form=form, status="unchecked")
        if owner:
            self.edge(owner, "step", step)
        for key, _ in scope.values():
            if self.nodes[key]["kind"] == "binder":
                self.edge(step, "context", key)
        return step

    def introduce(self, node, step, scope, target):
        action = node.children[0].text
        quantifier = "∀" if action == "take" else "∃"
        binder = self.nodes.get(target.get("binder"), {})
        if target.get("op") == quantifier:
            self.edge(step, "instantiates", binder["id"])
        elif action == "take" and target.get("op") == "⊆":
            left = self.nodes[target["args"][0]]
            if (left["type"] or "").startswith("Set "):
                self.bind(step, scope, node.children[1], "element", left["type"][4:])
            return None
        else:
            binder = {}
        if action == "choose":
            witness = self.expr(_one(node, "term"), scope, binder.get("type"))
            self.edge(step, "witness", witness)
            assigned = _one(node, "assignment")
            name = assigned.children[0].text if assigned else binder.get("name")
        else:
            name = node.children[1].text
        if binder and binder["name"] == name and binder["status"] == "resolved":
            # Proof actions may introduce a name after the statement was
            # parsed and before this quantifier becomes live.
            if name in scope:
                self.nodes[step]["status"] = "invalid"
                return None
            scope[name] = (binder["id"], binder["type"])
            return target["args"][0]
        self.nodes[step]["status"] = "unknown"
        return None

    def action(self, node, scope, owner, goal):
        first = node.children[0]
        step = self.step(node, _words(first).split()[0], owner, scope)
        target = self.nodes.get(goal, {})
        if first.text in {"take", "choose"}:
            return self.introduce(node, step, scope, target)
        if first.kind in {"premise", "fact"}:
            prop = self.expr(_one(first, "formula"), scope, "Prop")
            if first.kind == "fact":
                justification = _one(first, "justification")
                proof = _one(justification, "proof")
                if proof:
                    self.proof(proof, scope.copy(), step, prop)
                else:
                    self.reason(_one(justification, "reason"), scope, step)
            elif target.get("op") == "→":
                goal = target["args"][1]
            else:
                goal = None
            self.bind(step, scope, first.children[1], first.kind, "Proof", prop)
        elif first.kind == "witness":
            ref = _one(first, "reference")
            self.reference(step, ref, scope)
            fact = self.nodes.get(scope.get(_words(ref), (None,))[0], {})
            proposition = fact.get("proposition") or self.closed_claims.get(fact.get("id"))
            exists = self.nodes.get(proposition, {})
            binding = self.nodes.get(exists.get("binder"), {}) if exists.get("op") == "∃" else {}
            self.bind(step, scope, first.children[1], "witness", binding.get("type"))
            self.bind(step, scope, first.children[3], "property", "Proof")
        elif first.text == "contradiction":
            self.bind(step, scope, node.children[1], "contradiction", "Proof")
            goal = None
        elif first.text == "prove":
            side = _words(node.children[1])
            self.nodes[step]["side"] = side
            goal = target["args"][int(side == "right")] if target.get("op") == "∨" else None
        return goal

    def reason(self, node, scope, owner):
        first = node.children[0]
        label = "method" if first.kind == "METHOD" else "explicit" if first.text == "Lean" else first.kind
        if first.text in {"automatic", "auto"}:
            label = "automatic"
        if first.kind == "HOLE" or first.text in {"sorry", "admit"}:
            label = "unfinished"
        reason = self.record(node, "reason", form=label, value=_words(node),
                             status="open" if label == "unfinished" else "unchecked")
        if owner:
            self.edge(owner, "reason", reason)
        self.contents(node, scope, reason)

    def chain(self, node, scope, owner, goal=None):
        relation = self.nodes.get(goal, {})
        expected = None
        if relation.get("op") in {"=", "<", "≤"} and relation["status"] == "resolved":
            expected = self.nodes[relation["args"][0]]["type"]
        left = self.expr(_one(node, "term"), scope, expected)
        for part in node.children[3:]:
            if part.kind == "nextStep":
                if _one(part, "term"):
                    left = self.expr(_one(part, "term"), scope, expected)
                part = _one(part, "linkStep")
            step = self.step(part, "comparison", owner, scope)
            op = _words(_one(part, "order"))
            op = ALIASES.get(op, op)
            self.nodes[step]["op"] = op
            left_type = self.nodes[left]["type"]
            right = self.expr(_one(part, "term"), scope, left_type or expected)
            signature = (op, left_type, self.nodes[right]["type"])
            if signature in SIGNATURES:
                self.structure(step, [*signature, SIGNATURES[signature]])
            self.edge(step, "left", left)
            self.edge(step, "right", right)
            self.reason(_one(part, "reason"), scope, step)
            left = right

    def branches(self, node, scope, owner, goal):
        if node.kind == "cases":
            self.reference(owner, _one(node, "reference"), scope)
            branches = _one(node, "branches")
            hypotheses = [branches.children[1], branches.children[5]] if _one(branches, "strict") else [
                branches.children[2], branches.children[7]
            ]
        else:
            branches = node
        if node.kind == "induction":
            scope = scope.copy()
            self.reference(owner, node.children[1], scope)
            scope.pop(node.children[1].text, None)
        for index, proof in enumerate(_all(branches, "proof")):
            local = scope.copy()
            branch = self.record(proof, "branch", index=index)
            self.edge(owner, "branch", branch)
            subgoal = None
            if node.kind == "cases":
                self.bind(branch, local, hypotheses[index], "case", "Proof")
                subgoal = goal
            elif node.kind == "induction":
                # The written family supplies endpoint types even in the base
                # case, where the induction variable has left lexical scope.
                subgoal = goal
                if index:
                    self.bind(branch, local, node.children[-4], "predecessor", "ℕ")
                    self.bind(branch, local, node.children[-3], "induction", "Proof")
            elif node.kind == "parts" and self.nodes.get(goal, {}).get("op") == "∧":
                subgoal = self.nodes[goal]["args"][index]
            self.proof(proof, local, branch, subgoal)

    def proof(self, node, scope, owner, goal):
        for action in _all(node, "action"):
            goal = self.action(action, scope, owner, goal)
        finish = _one(node, "finish")
        first = finish.children[0]
        step = self.step(finish, first.text or first.kind, owner, scope)
        if goal:
            self.edge(step, "writtenGoal", goal)
        if first.kind == "chain":
            self.chain(first, scope, step, goal)
        elif first.kind in {"cases", "induction", "parts", "directions"}:
            self.branches(first, scope, step, goal)
        else:
            self.contents(finish, scope, step)

    def paper(self, node, scope):
        form = "equation" if node.kind == "display" else _words(node.children[0])
        value = _words(node.children[1])
        if node.kind == "heading":
            value = json.loads(value)
        key = self.record(node, "paper", form=form, value=value)
        if node.kind == "display":
            self.anchors.setdefault(value, []).append(key)
            self.edge(key, "formula", self.expr(_one(node, "formula"), scope, "Prop"))
        elif form == "reference":
            self.links.append((key, value))

    def visit(self, node, scope, owner=None):
        kind = node.kind
        if kind == "declaration":
            visibility = _one(node, "visibility")
            self.declaration(node.children[-1], scope, _words(visibility) if visibility else "public")
        elif kind in {"definition", "claim", "assertion"}:
            self.declaration(node, scope, "public")
        elif kind in {"module", "dependency"}:
            form, value = node.children[0].text, _words(node.children[1])
            key = self.record(node, "module", form=form, name=value)
            if form == "export":
                self.links.append((key, value))
        elif kind in {"heading", "display", "link"}:
            self.paper(node, scope)
        elif kind == "proof":
            self.proof(node, scope.copy(), owner, None)
        elif kind == "action":
            self.action(node, scope, owner, None)
        elif kind == "chain":
            self.chain(node, scope, owner)
        elif kind == "reason":
            self.reason(node, scope, owner)
        elif owner and kind == "reference":
            self.reference(owner, node, scope)
        elif kind in EXPRESSIONS:
            root = self.expr(node, scope)
            if owner:
                self.edge(owner, "expression", root)
        else:
            self.contents(node, scope, owner)

    def contents(self, node, scope, owner):
        if node.kind == "occurrence":
            return  # The ordinal selects a site, it is not a scalar argument.
        for child in node.children:
            self.visit(child, scope, owner)

    def build(self, root):
        self.visit(root, {})
        for key, name in self.links:
            targets = self.anchors.get(name, ())
            if len(targets) == 1:
                self.edge(key, "target", targets[0])
            self.nodes[key]["status"] = ("bound" if len(targets) == 1 else
                                         "ambiguous" if targets else "unknown")


def export(source: str, production: str = "document", *, unit: str = "Main") -> dict:
    """Build the deterministic public source view, including failed fragments."""
    if production not in GRAMMAR or not isinstance(unit, str) or not unit:
        raise ValueError("Expected a grammar production and nonempty source identity")
    data = source.encode()
    result = {
        "format": "lath.mir", "version": 2, "edgeVersion": 1, "grammar": 1, "catalog": 1,
        "unit": unit, "revision": hashlib.sha256(data).hexdigest(), "production": production,
        "verified": False, "tokens": [], "syntax": [], "nodes": [], "edges": [], "errors": [],
    }
    try:
        for token in tokens(source):
            result["tokens"].append({"kind": token.kind, "span": [token.start, token.end],
                                     "text": token.text})
        root = parse(source, production)
    except (ValueError, RecursionError) as error:
        offset = result["tokens"][-1]["span"][1] if result["tokens"] else 0
        if offset < len(data):
            result["tokens"].append({"kind": "invalid", "span": [offset, len(data)],
                                     "text": data[offset:].decode()})
        result["errors"].append("syntax.depth" if isinstance(error, RecursionError) else "syntax.invalid")
        result["syntax"].append({"id": "syntax", "kind": "invalid",
                                 "span": [0, len(data)], "children": []})
        return result
    graph = _Graph(root)
    graph.build(root)
    def rational_rule(row):
        return (row.get("form") == "scalar" and
                (row["value"] in ("common denominators", "cross multiplication", "cancellation") or
                 row["value"].startswith("cancellation ")))

    if any(r.get("implicit") or r.get("op") in ("abs", "max") or
           (r.get("form") == "scalar" and not rational_rule(r)) or
           (r.get("op") in ("-", "/") and r.get("type") == "ℝ") or
           r["kind"] == "declaration" and "." in r["name"] for r in graph.nodes.values()):
        result["extensions"] = {"realScalars": 1}
    if any("ℤ" in (r.get("type") or "") or r.get("op") == "↑ℤ" or
           (r.get("op") == "-" and r.get("type") == "ℕ") for r in graph.nodes.values()):
        result.setdefault("extensions", {})["integerScalars"] = 1
    if any("ℚ" in (r.get("type") or "") or r.get("op") in ("↑ℚ", "≠") or
           rational_rule(r) for r in graph.nodes.values()):
        result.setdefault("extensions", {})["rationalScalars"] = 1
    if any(r.get("form") == "replacement" for r in graph.nodes.values()):
        result.setdefault("extensions", {})["directedEquality"] = 1
    result.update(syntax=graph.syntax, nodes=list(graph.nodes.values()), edges=graph.edges)
    return result


def encode(graph):
    return json.dumps(graph, sort_keys=True, ensure_ascii=False, separators=(",", ":"),
                      allow_nan=False).encode()


def validate(graph, source: str, production: str = "document", *, unit: str = "Main"):
    """Check a decoded graph against an independently supplied source snapshot.

    Validation checks the export contract, not correspondence to Lean.
    """
    if not isinstance(graph, dict) or graph.get("verified") is not False:
        raise ValueError("An MIR export cannot certify a proof")
    try:
        offset = 0
        data = source.encode()
        for token in graph["tokens"]:
            start, end = token["span"]
            if start != offset or end <= start or data[start:end] != token["text"].encode():
                raise ValueError("Gap, overlap or changed token")
            offset = end
        if offset != len(data) or hashlib.sha256(data).hexdigest() != graph["revision"]:
            raise ValueError("Stale or truncated source")
        identities = [r["id"] for r in graph["syntax"] + graph["nodes"]]
        ids = set(identities)
        if len(ids) != len(identities):
            raise ValueError("Duplicate node")
        for row in graph["nodes"]:
            if "signature" in row:
                *key, result = row["signature"]
                if tuple(key) not in SIGNATURES or SIGNATURES[tuple(key)] != result:
                    raise ValueError("Invalid catalog selection")
        for edge in graph["edges"]:
            if edge["from"] not in ids or edge["to"] not in ids:
                raise ValueError("Dangling edge")
        # The closed schema also fixes order, roles, spans and all required
        # edges, including absent choices. Check the full snapshot on replay.
        if encode(graph) != encode(export(source, production, unit=unit)):
            raise ValueError("Unexpected MIR field or source projection")
    except (KeyError, AttributeError, TypeError, IndexError) as error:
        raise ValueError("Malformed MIR graph") from error
