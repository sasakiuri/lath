"""LS01 • Change in squared loss, retaining every list position."""

import re
import subprocess
import unittest

from tests.formal_finite import numeral, reject_changed, total
from tests.formal_fit import LOSS, SQUARES, Manuscript, checked, constants, links, projects
from tests.formal_functions import inspect, preview
from tests.formal_proofs import summarize
from tests.formal_scalars import EXAMPLES
from tests.qualification_editor import channel
from tests.qualification_h02 import packet, span
from tests.qualification_st01 import after


NAMES = "cross loss rowDifference collect difference normalFactor gap".split()
EXPECTED = {"Fit." + n: "definition" if n in ("cross", "loss") else "theorem" for n in NAMES}
BRIDGE = ("rows rowCount atPosition inputs outputs everyList totalMap total energy cross loss "
          "fromList fromListGap toList toListGap repeated empty").split()
INDEXED = {"IndexedRows." + n: "definition" if n in ("rows", "inputs", "outputs") else "theorem"
           for n in BRIDGE}
ADD, SUB, MUL, POW = "HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HPow.hPow"
TWO = numeral(2)
S, T = ["Sample.energy", 4, 3], ["Fit.cross", 4, 3, 2]
CHANGE = ["Eq", [SUB, ["Fit.loss", 4, 3, 2, 1], ["Fit.loss", 4, 3, 2, 0]],
          [MUL, [SUB, 1, 0], [SUB, [MUL, [ADD, 1, 0], S], [MUL, TWO, T]]]]
GAP = ["forall", ["Eq", [MUL, 0, S], T],
       ["Eq", [SUB, ["Fit.loss", 5, 4, 3, 2], ["Fit.loss", 5, 4, 3, 1]],
        [MUL, ["Sample.energy", 5, 4], [POW, [SUB, 2, 1], TWO]]]]


class LossChange(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        squares = Manuscript.read("Sample.Squares", SQUARES)
        cls.loss = Manuscript.read("Fit.LossChange", LOSS)
        cls.reference, cls.generated = projects(cls, squares, cls.loss)
        for project in (cls.reference, cls.generated):
            project.build("LeastSquares", (EXAMPLES / "LeastSquares.lean").read_text(encoding="utf-8"))

    def test_checked_identities(self):
        rows = checked(self, EXPECTED, self.reference, self.generated, self.loss)

        def proof(name, count):
            return after(rows["Fit." + name]["bodyExpr"], count, "lambda")

        self.assertEqual(proof("cross", 3), total(2, [MUL, [2, 0], [1, 0]]))
        self.assertEqual(proof("loss", 4), total(3, [
            POW, [SUB, [2, 0], [MUL, 1, [3, 0]]], TWO]))
        self.assertEqual(proof("rowDifference", 6), ["oneRow", [4, 0], [3, 0], 2, 1])
        self.assertEqual(after(rows["Fit.difference"]["typeExpr"], 5, "forall"), CHANGE)
        self.assertEqual(after(rows["Fit.gap"]["typeExpr"], 5, "forall"), GAP)
        combine = links(proof("collect", 5))
        self.assertEqual([step[0] for step in combine], ["Finset.sum_sub_distrib", "congrArg₂"])
        self.assertEqual([part[1][0] for part in combine[1][-2:]], ["Finset.mul_sum"] * 2)

        # The same index enters both the row identity and the weighted total.
        expand, apply, factor, collect = links(proof("difference", 5))
        self.assertEqual(expand, ["Eq.symm", ["Finset.sum_sub_distrib"]])
        self.assertEqual(apply, [
            "Finset.sum_congr", ["Eq.refl", ["Finset.univ"]],
            ["lambda", ["Fin", 4], ["lambda", ["Membership.mem", ["Finset.univ"], 0],
                                     ["Fit.rowDifference", 6, 5, 4, 3, 2, 1]]]])
        self.assertEqual(factor, ["Eq.symm", ["Finset.mul_sum", ["Finset.univ"],
                         ["lambda", ["Fin", 4], [SUB, [MUL, [ADD, 2, 1], [POW, [4, 0], TWO]],
                                                  [MUL, TWO, [MUL, [4, 0], [3, 0]]]]], [SUB, 1, 0]]])
        self.assertEqual(collect[-1], ["Fit.collect", 4, 3, 2, [ADD, 1, 0], TWO])
        print("  one polynomial identity at each index and a common outer factor")

        normal = links(proof("normalFactor", 5))
        self.assertEqual(normal[0][-1], ["Eq.symm", 0])
        self.assertEqual(normal[1][-2:], [["add_mul", 2, 1, 4], ["two_mul", [MUL, 1, 4]]])
        self.assertEqual(normal[2][0], "add_sub_add_right_eq_sub")
        self.assertEqual(normal[3], ["Eq.symm", ["sub_mul", 2, 1, 4]])
        first, use, group, commute, square = links(proof("gap", 6))
        self.assertEqual(first, ["Fit.difference", 5, 4, 3, 2, 1])
        self.assertEqual(use[-1], [
            "Fit.normalFactor", ["Sample.energy", 5, 4], ["Fit.cross", 5, 4, 3], 2, 1, 0])
        self.assertEqual(group[1][0], "mul_assoc")
        self.assertEqual(commute[0], "mul_comm")
        self.assertEqual(square[-1], ["Eq.symm", ["sq", [SUB, 2, 1]]])
        self.assertTrue(all("HDiv.hDiv" not in constants(row) for row in rows.values()))
        print("  only the gap needs the normal equation, no division and no sign premise")

    def test_every_list_position(self):
        bridge = (EXAMPLES / "IndexedRows.lean").read_text(encoding="utf-8")
        baseline, rows = (inspect(bridge, INDEXED, (), environment=p.env)
                          for p in (self.reference, self.generated))
        for name in INDEXED:
            self.assertEqual(summarize(rows[name]), summarize(baseline[name]), name)

        def goal(name, count):
            return after(rows["IndexedRows." + name]["typeExpr"], count, "forall")

        self.assertEqual(after(rows["IndexedRows.rows"]["bodyExpr"], 3, "lambda"),
                         ["List.ofFn", ["lambda", ["Fin", 2], ["Prod.mk", [2, 0], [1, 0]]]])
        self.assertEqual(goal("atPosition", 4), [
            "Eq", ["List.get", ["IndexedRows.rows", 3, 2, 1],
                   ["Fin.cast", ["Eq.symm", ["IndexedRows.rowCount", 3, 2, 1]], 0]],
            ["Prod.mk", [2, 0], [1, 0]]])
        self.assertEqual(goal("everyList", 1), [
            "Eq", ["IndexedRows.rows", ["List.length", 0],
                   ["IndexedRows.inputs", 0], ["IndexedRows.outputs", 0]], 0])
        self.assertEqual(goal("total", 4), [
            "Eq", ["LathRoadmap.total", 3, ["IndexedRows.rows", 2, 1, 0]],
            total(2, [4, [2, 0], [1, 0]])])
        self.assertEqual(goal("fromList", 5), CHANGE)
        self.assertEqual(goal("fromListGap", 5), GAP)
        self.assertEqual(goal("empty", 2), ["Eq", ["IndexedRows.rows", numeral(0), 1, 0], ["List.nil"]])
        for row, theorem in [
            ("fromList", "LathRoadmap.difference"), ("fromListGap", "LathRoadmap.gap"),
            ("toList", "Fit.difference"), ("toListGap", "Fit.gap"),
        ]:
            self.assertIn(theorem, constants(rows["IndexedRows." + row]))
        print("  17 checked declarations transport both identities in both directions")

        for duplicate in ("[(1, 2), (2, 1)]", "[(1, 2), (1, 2), (2, 1)]"):
            changed = bridge.replace("[(1, 2), (2, 1), (1, 2)]", duplicate)
            self.assertNotEqual(bridge, changed)
            proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=changed,
                                  capture_output=True, text=True, timeout=180, env=self.generated.env)
            self.assertEqual(proc.returncode, 1)
            self.assertIn("error: type mismatch", proc.stdout)
            self.assertIn(duplicate, proc.stdout)
            print("  rejected dropping or moving the repeated observation", duplicate)

    def test_changed_data(self):
        reject_changed(self, self.loss.text, self.generated.env, (
            ("scalarDifference(x(i), y(i), t, a)", "scalarDifference(x(i), x(i), t, a)",
             "y i - t * x i"),
            ("value ∑ i < n, x(i) * y(i)", "value ∑ i < n, x(i) * x(i)", "v * cross n x y"),
            ("collect(n, x, y, t + a, 2)", "collect(n, x, y, t + a, 1)", "2 * cross"),
            ("assume h : a * energy(n, x)", "assume h : t * energy(n, x)",
             "t * Sample.energy n x = cross n x y"),
            ("= energy(n, x) * (t - a) ^ 2", "= energy(n, x) * (t + a) ^ 2", "(t + a) ^ 2"),
        ), library=LOSS)
        before = self.loss.text.split("theorem gap\n", 1)[0]
        changed = self.loss.text.replace("  assume h : a * energy(n, x) = cross(n, x, y)\n", "")
        [issue] = preview(changed, accepted=False)["diagnostics"]
        self.assertEqual(issue["code"], "scope.unknown")
        start, end = issue["span"]
        self.assertEqual(changed.encode()[start:end], b"h")
        preserved = preview(before, library=LOSS)["emission"]
        self.assertEqual(preserved["names"], list(EXPECTED)[:-1])
        prefix, theorem, _ = self.loss.emitted.partition("theorem «gap»")
        self.assertTrue(theorem)
        self.assertEqual(preserved["code"], prefix + "end «Fit»\n")
        print("  deleting the normal equation leaves an unresolved occurrence of h", issue["span"])

    def test_calculation_views(self):
        uri = "file:///LossChange.lath"
        source = ("-- 𝕊\n" + self.loss.text).replace("\n", "\r\n")
        mir = preview(source, library=LOSS)["mir"]
        nodes = [n for n in mir["nodes"] if "equality" in n]
        blocks = re.findall(r"  calculation\r\n(.*?)end\r\n", source, re.DOTALL)
        expected = []
        for block in blocks:
            lhs, *steps = block.rstrip("\r\n").split("\r\n      = ")
            left = lhs.strip()
            for number, step in enumerate(steps, 1):
                right, reason = step.split("\r\n        by ", 1)
                prefix = left + "\r\n      " if number == 1 else ""
                region = span(source, prefix + "= " + step + "\r\n")
                message = f"{left} = {right}\nby {reason}"
                expected.append((number, reason, region, message))
                left = right
        self.assertEqual([n for n, *_ in expected], [1, 2, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 5])
        with channel(self, "lsp") as (send, get):
            send(packet("initialize", 1, capabilities={}))
            self.assertTrue(get()["result"]["capabilities"]["hoverProvider"])
            send(packet("initialized"), packet("textDocument/didOpen", textDocument=dict(
                uri=uri, languageId="lath", version=1, text=source)))
            for phase in ("unchecked", "checking", "rejected"):
                self.assertEqual(get()["params"]["state"], phase)
            published = get()["params"]
            self.assertEqual([d["code"] for d in published["diagnostics"]], ["module.environment"])
            for i, (step, node) in enumerate(zip(expected, nodes, strict=True), 2):
                number, reason, region, message = step
                send(packet("textDocument/hover", i, textDocument=dict(uri=uri),
                            position=span(source, "by " + reason)["start"]))
                reply = get()
                self.assertEqual(reply["id"], i)
                view = reply["result"]
                self.assertEqual(view["range"], region)
                self.assertEqual(view["contents"]["value"], message)
                self.assertEqual(view["data"]["link"], node["id"])
                self.assertEqual(view["data"]["number"], number)
                self.assertEqual(view["data"]["revision"], mir["revision"])
                self.assertEqual(view["data"]["snapshot"], published["snapshot"])
                self.assertFalse(view["data"]["verified"])
                print("  equality", number, repr(message))
            send(packet("shutdown", 17))
            self.assertIsNone(get()["result"])
            send(packet("exit"))
