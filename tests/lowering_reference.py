"""Compare the shared manuscript domain with the frozen Python MIR v1 oracle.

The v1 checker can search for proofs. Lowering cannot. Check each request for
a proof, including failed searches, at its original position before any search.
No v2 implementation or snapshot supplies expected mathematical expressions.
"""

from collections import defaultdict
import json
import subprocess
import unittest

from benchmarks.completion import mask, sources
from lath.mir import export
from lath.syntax import parse
from tests.qualification_mir import ROOT, examples


def benchmarks():
    for name in ("benchmarks/sandwich.lath", "benchmarks/two_steps.lath"):
        yield name, (ROOT / name).read_bytes().decode()
    # The first five unmodified examples already belong to examples().
    for source in sources()[5:]:
        yield "calculation:" + parse(source)[0].claim.name, source


def holes():
    for source in sources():
        (theorem,) = parse(source)
        for step in theorem.steps:
            yield f"hole:{theorem.claim.name}:{step.line}", mask(source, "?missing", step.line)


def documents():
    for name, source in examples():
        # Enumerate the intersection up front. A new parse error must fail the
        # comparison instead of silently shrinking the reference domain.
        if not name.startswith("case:") or name == "case:prematureWitness:False":
            yield name, source


def variants():
    # Old alias spellings, a Unicode comment under CRLF, and disjoint scopes
    # with the same displayed name are already covered by the v1 unit tests.
    corpus = dict(documents())
    split = corpus["examples/split_bound.lath"]
    larger = corpus["examples/semantic/clearly.lath"]
    bound = corpus["examples/strict_bound.lath"]
    yield "same-spelling", split.replace("heq", "hlt")
    yield "alpha-renamed", larger.replace("x", "t").replace(" y", " w")
    yield "crlf", ("-- ℕ → ℝ\n" + bound).replace("\n", "\r\n")
    yield "ascii", bound.replace("≤", "<=")
    multiply = sources()[6]
    for glyph in ("×", "·"):
        yield "multiply:" + glyph, multiply.replace("*", glyph)
    for source in sources():
        yield "automatic:" + parse(source)[0].claim.name, mask(source, "auto")


LIBRARY = {
    "lt_add_one", "Nat.zero_le", "Nat.succ_le_succ", "rfl", "add_comm",
    "mul_assoc", "pow_two", "mul_add", "lt_trans",
}


def misplaced_library_names():
    # Every known head appears twice on a line. Only its first occurrence
    # can resolve to a library lemma. No fresh local binder was introduced.
    for name in sorted(LIBRARY):
        source = next(src for src in sources() if "by " + name in src)
        yield "misplaced:" + name, source.replace("by " + name, f"by {name} {name}", 1)


def substitute(term, choices):
    """All variables in these quantifier-free bodies have disjoint IDs."""
    op, typ, *args = term
    if op == "reference":
        return choices.get(args[0], term)
    if op == "number":
        return term
    return [op, typ, *(substitute(a, choices) for a in args)]


class ReferenceTests(unittest.TestCase):
    def compare_batch(self, fixtures, count):
        data = [dict(unit=name, source=source) for name, source in fixtures]
        self.assertEqual(len(data), count)
        self.assertEqual(len({row["unit"] for row in data}), count)
        process = subprocess.run(
            [ROOT / "target/release/lath-preview", "resolve-batch"],
            input=json.dumps(data, ensure_ascii=False).encode(),
            cwd=ROOT, capture_output=True, timeout=90,
        )
        self.assertEqual(process.returncode, 0, process.stderr)
        self.assertEqual(process.stderr, b"")
        results = json.loads(process.stdout)
        self.assertIsInstance(results, list)
        for row, result in zip(data, results, strict=True):
            with self.subTest(unit=row["unit"]):
                self.compare(row["unit"], row["source"], result)

    def test_reference_documents(self):
        self.compare_batch(documents(), 100)

    def test_reference_benchmarks(self):
        self.compare_batch(benchmarks(), 7)
        self.compare_batch(variants(), 16)
        self.compare_batch(misplaced_library_names(), 9)

    def test_reference_holes(self):
        self.compare_batch(holes(), 16)

    def compare(self, unit, source, result):
        old = export(parse(source), source)
        mir = result["mir"]
        self.assertIs(result["verified"], False)
        self.assertIs(mir["verified"], False)
        self.assertEqual((mir["unit"], mir["revision"]), (unit, old["revision"]))
        self.assertEqual(mir["errors"], [])
        self.data = source.encode()
        self.spans = {node["id"]: node["span"] for node in mir["syntax"]}
        self.nodes = {node["id"]: node for node in mir["nodes"]}
        self.assertEqual(len(self.nodes), len(mir["nodes"]))
        self.edges = defaultdict(list)
        for edge in mir["edges"]:
            self.edges[edge["from"], edge["role"]].append(edge["to"])
        self.ids = {}
        self.bodies = {}
        self.queries = []
        self.library = []
        self.misplaced = []
        self.origins = {}
        declarations = [node for node in mir["nodes"] if node["kind"] == "declaration"]
        self.assertEqual(
            [(d["id"], d["name"]) for d in result["declarations"]],
            [(d["id"], d["name"]) for d in declarations],
        )
        for decl, node in zip(old["declarations"], declarations, strict=True):
            self.assertEqual((node["form"], node["name"]), (decl["kind"], decl["id"]))
            self.assertEqual(self.line(node), decl["line"])
            self.identify(decl, node)
            if decl["kind"] == "definition":
                self.assertEqual(node["type"], "ℝ → ℝ")
                parameter = self.one(node, "binds")
                self.binder(decl["parameter"], parameter, "parameter")
                body = self.term(self.one(node, "body"))
                self.assertEqual(body, self.reference(decl["body"]))
                self.bodies[node["id"]] = (parameter["id"], body)
            else:
                self.theorem(decl, node)
        self.assertEqual(set(self.ids.values()), {
            node["id"] for node in mir["nodes"] if node["kind"] in {"declaration", "binder"}
        })
        self.check_obligations(old, result, unit)

    def targets(self, node, role):
        return [self.nodes[key] for key in self.edges[node["id"], role]]

    def one(self, node, role):
        (target,) = self.targets(node, role)
        return target

    def line(self, node):
        start, end = self.spans[node["origin"]]
        self.assertTrue(0 <= start < end <= len(self.data))
        self.data[start:end].decode()
        return self.data[:start].count(b"\n") + 1

    def identify(self, old, new):
        # Pair by declaration, branch and binding order, never by spelling.
        self.assertNotIn(old["id"], self.ids)
        self.assertNotIn(new["id"], self.ids.values())
        self.ids[old["id"]] = new["id"]

    def binder(self, old, new, role, split=None):
        typ = old["type"] if isinstance(old["type"], str) else "Proof"
        self.assertEqual((new["name"], new["role"], new["type"]), (old["name"], role, typ))
        # v1 attaches synthetic branch binders to the split line. The new
        # origin is the actual name in a case heading after the split.
        if split is None:
            self.assertEqual(self.line(new), old["line"])
        else:
            self.assertEqual(self.line(split), old["line"])
            self.assertGreater(self.line(new), old["line"])
        start, end = self.spans[new["origin"]]
        self.assertEqual(self.data[start:end].decode(), old["name"])
        self.identify(old, new)
        if role == "premise":
            self.assertEqual(self.term(self.one(new, "proposition")), self.reference(old["type"]))

    def reference(self, expr):
        """Translate the frozen v1 typed tree into ordered obligation terms."""
        op, typ = expr["op"], expr["type"]
        if op == "number":
            return [op, typ, expr["value"]]
        if op == "bound":
            return ["reference", typ, self.ids[expr["ref"]]]
        if "left" in expr:
            return [op, typ, self.reference(expr["left"]), self.reference(expr["right"])]
        args = [self.reference(child) for child in expr["args"]]
        if op == "call":
            return ["apply", typ, ["reference", "ℝ → ℝ", self.ids[expr["ref"]]], *args]
        if op == "^":
            self.assertEqual(args[1:], [["number", "ℕ", "2"]])
            return ["^ 2", typ, args[0]]
        return ["↑" if op == "cast" else op, typ, *args]

    def term(self, node):
        op, typ = node["op"], node["type"]
        self.assertEqual(node["status"], "resolved")
        self.assertEqual(self.edges[node["id"], "operand"], node["args"])
        if op == "reference":
            target = self.one(node, "refers")
            self.assertEqual((target["id"], target["name"]), (node["ref"], node["value"]))
            return [op, typ, target["id"]]
        if op == "number":
            return [op, typ, node["value"]]
        return [op, typ, *(self.term(child) for child in self.targets(node, "operand"))]

    def unfold(self, term):
        # The old checker unfolded definitions before search. Independently
        # replay beta-reduction of the *actual* body for the second comparison.
        op, typ, *args = term
        if op in ("number", "reference"):
            return term
        if op == "apply":
            function, value = args
            parameter, body = self.bodies[function[2]]
            return self.unfold(substitute(body, {parameter: value}))
        return [op, typ, *(self.unfold(a) for a in args)]

    def theorem(self, decl, node):
        statement, proof = decl["statement"], decl["proof"]
        parameters = statement["parameters"]
        premises = statement["assumptions"]
        bindings = parameters + premises
        for old, new in zip(bindings, self.targets(node, "binds"), strict=True):
            self.binder(old, new, "parameter" if old in parameters else "premise")

        body = self.one(node, "conclusion")
        self.assertEqual(self.line(body), statement["goalLine"])
        for quantifier in statement["quantifiers"]:
            self.assertEqual((body["op"], body["type"]), (quantifier["op"], "Prop"))
            binder = self.one(body, "binds")
            self.assertEqual(body["binder"], binder["id"])
            self.binder(quantifier, binder, "quantifier")
            body = self.one(body, "operand")
        family = self.term(body)
        self.assertEqual(family, self.reference(statement["goal"]))

        *actions, finish = self.targets(node, "step")
        context = [self.ids[b["id"]] for b in bindings]
        choices = {}
        for action, step in zip(proof["actions"], actions, strict=True):
            binder = self.ids[action["ref"]]
            self.assertEqual(self.edges[step["id"], "context"], context)
            self.assertEqual(self.edges[step["id"], "instantiates"], [binder])
            self.assertEqual((step["form"], self.line(step)), (action["kind"], action["line"]))
            if action["kind"] == "choose":
                value = self.term(self.one(step, "witness"))
                self.assertEqual(value, self.reference(action["witness"]))
                choices[binder] = value
            context.append(binder)

        parts = [finish]
        split = proof.get("split")
        if split:
            self.assertEqual((finish["form"], self.line(finish)), (split["kind"], split["line"]))
            self.assertEqual(self.edges[finish["id"], "context"], context)
            subject = self.ids[split["ref"]]
            self.assertEqual(self.one(self.one(finish, "uses"), "refers")["id"], subject)
            if split["kind"] == "induction":
                context.remove(subject)
            parts = self.targets(finish, "branch")

        for index, (branch, part) in enumerate(zip(proof["branches"], parts, strict=True)):
            final = part
            local = dict(choices)
            extra = branch["parameters"] + branch["assumptions"]
            if split:
                final = self.one(part, "step")
                self.assertEqual(part["index"], index)
                induction = split["kind"] == "induction"
                labels = ("zero", "succ") if induction else ("lt", "eq")
                self.assertEqual(branch["label"], labels[index])
                for old, new in zip(extra, self.targets(part, "binds"), strict=True):
                    role = "predecessor" if old in branch["parameters"] else "induction"
                    self.binder(old, new, role if induction else "case", finish)
                if induction:
                    local[subject] = ["number", "ℕ", "0"] if index == 0 else [
                        "+", "ℕ", ["reference", "ℕ", self.ids[extra[0]["id"]]],
                        ["number", "ℕ", "1"],
                    ]
            self.assertEqual(self.edges[final["id"], "writtenGoal"], [body["id"]])
            goal = substitute(family, local)
            self.assertEqual(goal, self.reference(branch["goal"]))
            scope = context + [self.ids[b["id"]] for b in extra]
            facts = {self.ids[b["id"]]: self.reference(b["type"])
                     for b in premises + branch["assumptions"]}
            self.assertEqual(self.edges[final["id"], "context"], scope)
            steps = self.targets(final, "step") if final["form"] == "chain" else [final]
            for old, step in zip(branch["steps"], steps, strict=True):
                self.step(old, step, goal, local, scope, facts)

    def step(self, old, step, goal, choices, scope, facts):
        key, form = step["id"], step["form"]
        self.assertEqual(self.edges[key, "context"], scope)
        self.assertNotIn(old["id"], self.origins)
        self.origins[old["id"]] = key
        reason = None
        if form in ("comparison", "by"):
            self.assertEqual(self.line(step), old["line"])
            if form == "comparison":
                goal = [step["op"], "Prop", *(substitute(self.term(self.one(step, role)), choices)
                                             for role in ("left", "right"))]
            reason = self.one(step, "reason")
            name = old["reason"]
            self.assertEqual((reason["value"], self.line(reason)), (name, old["line"]))
            if "method" in old:
                self.assertEqual((reason["form"], name), ("method", old["method"]))
            elif name == "auto":
                self.assertEqual(reason["form"], "automatic")
            elif name.startswith("?"):
                self.assertEqual((reason["form"], reason["status"]), ("unfinished", "open"))
            else:
                uses = self.targets(reason, "uses")
                head = name.split()[0]
                if head in LIBRARY:
                    self.assertEqual(uses[0]["name"], head)
                    start, _ = self.spans[reason["origin"]]
                    self.assertEqual(self.spans[uses[0]["origin"]], [start, start + len(head)])
                    self.assertEqual(self.edges[uses[0]["id"], "refers"], [])
                    self.library.append(dict(id=uses[0]["id"], name=head, reason=reason["id"]))
                    if name.split()[1:2] == [head]:
                        self.assertEqual(uses[1]["name"], head)
                        second = start + len(head) + 1
                        self.assertEqual(self.spans[uses[1]["origin"]], [second, second + len(head)])
                        self.misplaced.append(uses[1]["origin"])
                refs = [ref for use in uses
                        for ref in self.edges[use["id"], "refers"]]
                self.assertEqual(refs, [self.ids[ref] for ref in old["refs"]])
        else:
            self.assertEqual(old["reason"], "auto")
            expressions = self.targets(step, "expression")
            name = form
            if "premise" in old:
                self.assertEqual(form, "since")
                premise, conclusion, restated = expressions
                self.assertEqual(self.line(premise), old["premiseLine"])
                self.assertEqual(substitute(self.term(restated), choices), goal)
                proposed = substitute(self.term(premise), choices)
                self.assertEqual(proposed, self.reference(old["premise"]))
                self.queries.append((key, None, "premise", proposed, scope, facts))
            else:
                self.assertEqual(form, "conclusion")
                (conclusion,) = expressions
            self.assertEqual(self.line(conclusion), old["line"])
            self.assertEqual(substitute(self.term(conclusion), choices), goal)
        self.assertEqual(goal, self.reference(old.get("writtenGoal", old["goal"])))
        self.assertEqual(self.unfold(goal), self.reference(old["goal"]))
        self.queries.append((key, reason and reason["id"], name, goal, scope, facts))

    def check_obligations(self, old, result, unit):
        self.assertIs(result["complete"], not result["diagnostics"])
        self.assertEqual(result["libraryUses"], self.library)
        issues = result["diagnostics"]
        if unit.startswith("misplaced:"):
            self.assertEqual([d["code"] for d in old["diagnostics"]], ["proof.unknown_reason"])
            (origin,) = self.misplaced
            self.assertEqual([(d["code"], d["origin"]) for d in issues],
                             [("scope.unbound", origin)])
            self.assertEqual(result["declarations"][-1]["state"], "rejected")
        elif not old["diagnostics"]:
            self.assertEqual(issues, [])
            self.assertTrue(all(d["state"] == "pending" for d in result["declarations"]))
        actual = result["obligations"]
        for expected, query in zip(self.queries, actual, strict=True):
            self.assertEqual(query["arguments"], [])
            self.assertEqual(tuple(query[k] for k in (
                "step", "reason", "name", "goal", "context", "premises"
            )), expected)
        # The v1 oracle reports only holes and failed proof searches. All of
        # them must still be open requests in the lowered document.
        unresolved = old["obligations"]
        self.assertEqual(len(unresolved), int(unit.startswith("hole:") or unit.endswith(":True")))
        for row in unresolved:
            key = self.origins[row["ref"]]
            (query,) = [q for q in actual if q["step"] == key]
            reason = self.nodes[query["reason"]]
            self.assertEqual(self.line(reason), row["line"])
            if unit.startswith("hole:"):
                self.assertEqual((row["status"], reason["status"]), ("hole", "open"))
                self.assertEqual(result["declarations"][-1]["state"], "incomplete")
                self.assertEqual([(d["code"], d["origin"]) for d in issues],
                                 [("proof.hole", reason["origin"])])
            else:
                self.assertEqual((row["status"], reason["form"]), ("unresolved", "method"))
                # These four methods already have local rules in S03. The
                # others still require the proof search stage after lowering.
                code = {
                    "reflexivity": "proof.reflexivity",
                    "adding one": "proof.adding_one",
                    "nonnegativity of natural numbers": "proof.natural",
                    "monotonicity of the successor": "proof.successor",
                }.get(reason["value"])
                if code:
                    self.assertEqual(result["declarations"][-1]["state"], "rejected")
                    self.assertTrue(any(d["code"] == code and d["origin"] == reason["origin"]
                                        for d in result["diagnostics"]))
