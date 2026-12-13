import json
import unittest

from lath.check import materialize, revision
from lath.mir import alpha_equivalent, export, syntax_expr
from lath.model import ParseError
from lath.syntax import parse
from lath.terms import expr
from lath.verify import verify
from tests.test_branches import INDUCT, SPLIT
from tests.test_check import BOUND, DEPENDENT
from tests.test_shortcuts import LARGER, SINCE
from tests.test_syntax import EXAMPLES


def project(source, *, lean=False, **kwargs):
    return export(parse(source, lean=lean), source, **kwargs)


def without_locations(value):
    if isinstance(value, list):
        return [without_locations(v) for v in value]
    if isinstance(value, dict):
        return {
            k: without_locations(v)
            for k, v in value.items()
            if k not in {"line", "goalLine", "premiseLine"}
        }
    return value


class MirTests(unittest.TestCase):
    def test_paired_sources_have_the_same_semantic_nodes(self):
        for path in EXAMPLES.glob("*.lean"):
            with self.subTest(path=path):
                source = path.with_suffix(".lath").read_text()
                result = project(source)
                lean = project(path.read_text(), lean=True)
                self.assertEqual((result["format"], result["version"]), ("lath.mir", 1))
                self.assertEqual(result["revision"], revision(source))
                self.assertFalse(result["verified"])
                self.assertEqual(json.loads(json.dumps(result)), result)
                self.assertEqual(result, project(source))
                self.assertEqual(
                    without_locations(export(materialize(parse(source)), source)["declarations"]),
                    without_locations(lean["declarations"]),
                )

    def test_syntax_nodes_have_no_ir_annotations(self):
        x = {"op": "name", "value": "x"}
        two = {"op": "number", "value": "2"}
        call = {"op": "call", "value": "f", "args": [x]}
        square = {"op": "^", "args": [call, two]}
        self.assertEqual(syntax_expr(expr("f x ^ 2 × 02")), {"op": "*", "args": [square, two]})
        self.assertEqual(syntax_expr(expr("(↑x : ℝ)")), {"op": "cast", "args": [x]})

    def test_alpha_equivalence_preserves_order_and_binding(self):
        claim = parse(LARGER)[0].claim
        renamed = LARGER.replace("x", "t").replace(" y", " w")
        self.assertTrue(alpha_equivalent(claim, parse(renamed)[0].claim))
        for changed in (
            LARGER.replace("∀ x ∈ ℝ, ∃ y", "∃ y ∈ ℝ, ∀ x").replace("choose y =", "choose"),
            LARGER.replace("x < y", "y < x"),
            LARGER.replace("x < y", "x ≤ y"),
        ):
            self.assertFalse(alpha_equivalent(claim, parse(changed)[0].claim))
        other = BOUND.replace("hab", "h").replace("a,", "u,").replace(" a ", " u ")
        self.assertTrue(alpha_equivalent(parse(BOUND)[0].claim, parse(other)[0].claim))
        for changed in (BOUND.replace("a ≤ b", "a < b"), BOUND.replace("ℝ", "ℕ")):
            self.assertFalse(alpha_equivalent(parse(BOUND)[0].claim, parse(changed)[0].claim))
        draft = other.replace("by h\n", "by ?missing\n")
        self.assertFalse(verify(draft, against=BOUND)["statementPreserved"])

    def test_unbound_and_shadowing_fail_with_positions(self):
        swapped = LARGER.replace("∀ x ∈ ℝ, ∃ y", "∃ y ∈ ℝ, ∀ x").replace(
            "take x\n  choose y = x + 1", "choose y = x + 1\n  take x"
        )
        for source, line in [
            (swapped, 4),
            (BOUND.replace("show a", "show z"), 5),
            (BOUND.replace("hab :", "a :"), 3),
            (BOUND.replace("show a", "show ∃ a : ℝ, a"), 5),
            (SINCE.replace("since 0", "since t"), 6),
            (SPLIT.replace("inequality hlt", "inequality hab"), 7),
            ("define f(x : ℝ) = x\ndefine g(f : ℝ) = f f\n", 2),
        ]:
            with self.subTest(source=source), self.assertRaises(ParseError) as error:
                project(source)
            self.assertEqual(error.exception.line, line)
        invalid = parse(BOUND.replace("show a", "show z"))[0].claim
        with self.assertRaises(ParseError):
            alpha_equivalent(invalid, invalid)

    def test_definition_and_unfolded_step_are_distinct(self):
        source = (EXAMPLES / "semantic/reasoning.lath").read_text()
        definition, theorem, *_ = project(source)["declarations"]
        self.assertEqual(definition["kind"], "definition")
        base, exponent = definition["body"]["args"]
        self.assertEqual(base["ref"], definition["parameter"]["id"])
        self.assertEqual((base["type"], exponent["type"]), ("ℝ", "ℕ"))
        call = theorem["statement"]["goal"]["left"]
        self.assertEqual((call["op"], call["ref"]), ("call", definition["id"]))
        step = theorem["proof"]["branches"][0]["steps"][0]
        self.assertEqual(step["writtenGoal"]["left"], call)
        self.assertEqual(step["goal"]["left"]["op"], "^")
        altered = project(source.replace("t ^ 2", "t * t"))["declarations"][0]
        self.assertNotEqual(definition["body"], altered["body"])

    def test_cast_source_and_target(self):
        embed, reflect = project((EXAMPLES / "semantic/maps.lath").read_text())["declarations"]
        cast = embed["statement"]["goal"]["left"]
        self.assertEqual((cast["op"], cast["type"], cast["args"][0]["type"]), ("cast", "ℝ", "ℕ"))
        self.assertEqual(reflect["statement"]["assumptions"][0]["type"]["left"]["op"], "cast")
        self.assertEqual(reflect["statement"]["goal"]["left"]["type"], "ℕ")

    def test_congruence_has_a_natural_exponent_premise(self):
        source = """theorem squares
  let x, y ∈ ℝ
  assume h : x = y
  show x ^ 2 = y ^ 2
proof
  clearly x ^ 2 = y ^ 2
end
"""
        (theorem,) = project(source)["declarations"]
        step = theorem["proof"]["branches"][0]["steps"][0]
        base, exponent, congr = step["inferences"]
        self.assertEqual(congr["premises"], [base["goal"], exponent["goal"]])
        self.assertEqual(base["goal"]["left"]["type"], "ℝ")
        self.assertEqual(exponent["goal"]["left"]["type"], "ℕ")

    def test_quantifiers_witness_and_trace(self):
        (theorem,) = project(SINCE)["declarations"]
        take, choose = theorem["proof"]["actions"]
        x, y = theorem["statement"]["quantifiers"]
        self.assertEqual((take["ref"], choose["ref"]), (x["id"], y["id"]))
        self.assertEqual(choose["witness"]["args"][0]["ref"], x["id"])
        self.assertEqual(theorem["statement"]["goal"]["right"]["ref"], y["id"])
        (branch,) = theorem["proof"]["branches"]
        self.assertEqual(branch["goal"]["right"], choose["witness"])
        (step,) = branch["steps"]
        self.assertEqual((step["premiseLine"], step["line"]), (6, 7))
        first, last = step["inferences"]
        self.assertEqual(first["goal"], step["premise"])
        self.assertEqual(last["premises"], [first["goal"]])
        self.assertEqual(last["bindings"]["a"]["ref"], x["id"])
        self.assertEqual(last["goal"], step["goal"])

    def test_branch_local_facts(self):
        # Reusing a spelling across disjoint branches still yields different references.
        (theorem,) = project(SPLIT.replace("heq", "hlt"))["declarations"]
        strict, equal = theorem["proof"]["branches"]
        self.assertNotEqual(strict["assumptions"][0]["id"], equal["assumptions"][0]["id"])
        for branch in [strict, equal]:
            (fact,) = branch["assumptions"]
            first = branch["steps"][0]
            self.assertEqual(first["refs"], [fact["id"]])
            self.assertEqual(first["goal"], fact["type"])
        (theorem,) = project(INDUCT)["declarations"]
        zero, succ = theorem["proof"]["branches"]
        self.assertEqual((zero["parameters"], zero["assumptions"]), ([], []))
        (hypothesis,) = succ["assumptions"]
        self.assertEqual(hypothesis["type"]["left"]["ref"], succ["parameters"][0]["id"])
        self.assertEqual(succ["steps"][0]["refs"], [hypothesis["id"]])

    def test_failed_search_holes_and_dependency_provenance(self):
        for source, kwargs, status in (
            (SINCE, {"budget": 0}, "budget_exhausted"),
            (SINCE.replace("0 < 1", "1 < 0"), {}, "unresolved"),
            (DEPENDENT.replace("by h\n", "by ?missing\n"), {}, "hole"),
        ):
            result = project(source, **kwargs)
            (obligation,) = result["obligations"]
            first = result["declarations"][0]
            self.assertFalse(first["localChecksPassed"])
            step = first["proof"]["branches"][0]["steps"][0]
            self.assertEqual(
                obligation, {"ref": step["id"], "line": step["line"], "status": status}
            )
            self.assertNotIn("term", step)
            self.assertFalse(result["verified"])
            if status == "hole":
                self.assertEqual(result["declarations"][1]["dependencies"], [first["id"]])
                self.assertEqual(result["diagnostics"][-1]["code"], "proof.incomplete_dependency")
