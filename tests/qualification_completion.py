"""N03 public completion controls over the original sources and checked Lean evidence."""

from hashlib import sha256
import json
import subprocess
import unittest

from lath.backend import ROOT, LeanWorker
from lath.verify import verify
from tests import qualification_derivations as derivations
from tests import qualification_explicit as replay
from tests.completion_cases import damaged, expected_error, inapplicable
from tests.qualification_derivations import request
from tools.spec_catalog import METHODS, method_source


PROBE = ROOT / "target/release/examples/completion_probe"
CHOICE = """theorem selected
  let P : Prop
  assume earlier : P
  assume later : P
  show P
proof
  by automatic reasoning
end
theorem written
  let P : Prop
  assume earlier : P
  assume later : P
  show P
proof
  by later
end
"""
CHOICE_LEAN = """import Mathlib.Data.Real.Basic
theorem selected (P : Prop) (earlier later : P) : P := earlier
theorem written (P : Prop) (earlier later : P) : P := later
"""


def invoke(inputs, mode="compile"):
    payload = json.dumps(inputs, ensure_ascii=False, allow_nan=False).encode()
    p = subprocess.run([PROBE, mode], cwd=ROOT, input=payload, capture_output=True, timeout=900)
    if p.returncode or p.stderr:
        raise AssertionError((p.returncode, p.stderr))
    reports = json.loads(p.stdout, object_pairs_hook=replay.unique)
    if not isinstance(reports, list) or len(reports) != len(inputs):
        raise AssertionError("Missing or extra completion report")
    return reports


def excerpt(data, span):
    start, end = span
    if not (type(start) is type(end) is int and 0 <= start < end <= len(data)):
        raise AssertionError(f"Invalid byte range {span}")
    return data[start:end].decode()


def guided():
    source = (ROOT / "examples/semantic/larger.lath").read_bytes().decode()
    return request(source, "Guided")


class CompletionTests(unittest.TestCase):
    def check_report(self, q, report, checked=False):
        """Reconstruct the evidence joins from the MIR and the two endpoint reports."""
        source = q["source"].encode()
        self.assertEqual(report["unit"], q["unit"])
        self.assertEqual(report["revision"], sha256(source).hexdigest())
        self.assertIs(report["verified"], checked)
        self.assertEqual(report["state"] == "verified", checked)
        result = report["completion"]
        self.assertEqual(result["version"], 1)
        self.assertEqual(result["source"], [0, len(source)])
        self.assertEqual(result["budget"], q["budget"])
        self.assertEqual(result["evidence"], "checked" if checked else "unavailable")

        resolution = report["resolution"] or {}
        mir = resolution.get("mir") or {}
        nodes = {n["id"]: n for n in mir.get("nodes", [])}
        spans = {s["id"]: s["span"] for s in mir.get("syntax", [])}
        emitted = report["emission"]
        locations = {r["id"]: r for r in emitted["origins"]} if emitted else {}
        wrappers = {s["children"][-1]: s["span"] for s in mir.get("syntax", [])
                    if s["kind"] == "declaration"}
        declarations = result["declarations"]
        if checked:
            self.assertEqual(len(declarations), len(report["first"]["result"]["declarations"]))
        for index, (summary, decl) in enumerate(zip(
                declarations, resolution.get("declarations", []), strict=True)):
            key = decl["id"]
            self.assertEqual((summary["id"], summary["name"]), (key, decl["name"]))
            self.assertEqual(summary["source"], wrappers[nodes[key]["origin"]])
            self.assertIn(decl["name"], excerpt(source, summary["source"]))
            if emitted:
                self.assertEqual(locations[key]["source"], summary["source"])
            if not checked:
                for field in ("index", "term", "instances", "axioms", "dependencies"):
                    self.assertIsNone(summary[field])
                continue
            self.assertEqual(summary["index"], index)
            for stage in ("first", "second"):
                actual = report[stage]["result"]["declarations"][index]
                self.assertEqual(actual["name"], decl["name"])
                self.assertEqual(summary["term"], actual["bodyExpr"]["root"])
                self.assertEqual(summary["instances"], actual["instances"])
                for part in ("typeExpr", "bodyExpr"):
                    ids = [i for i, node in enumerate(actual[part]["nodes"])
                           if node["kind"] == "app"
                           and node["binderInfo"] == "Lean.BinderInfo.instImplicit"]
                    self.assertEqual(summary["instances"][part], ids)
                audit = report["audit"]["inventories"][stage][decl["name"]]
                for field in ("axioms", "dependencies"):
                    self.assertEqual(summary[field], audit[field])

        def identity(row):
            return row["step"], row["reason"], row["name"]

        trace = report["derivations"]
        indices = {identity(t): i for i, t in enumerate(trace)}
        work, used = {}, []
        entries = result["entries"]
        for entry, target in zip(entries, resolution.get("obligations", []), strict=True):
            for field in ("step", "reason", "name", "goal", "context", "premises"):
                self.assertEqual(entry[field], target[field])
            step = entry["step"]
            origin = entry["reason"] or step
            self.assertEqual(entry["source"], spans[nodes[step]["origin"]])
            self.assertEqual(entry["origin"], spans[nodes[origin]["origin"]])
            start, end = entry["source"]
            (owner,) = [d for d in declarations if d["source"][0] <= start < end <= d["source"][1]]
            self.assertEqual(entry["declaration"], owner["name"])
            self.assertTrue(start <= entry["origin"][0] < entry["origin"][1] <= end)
            self.assertTrue(excerpt(source, entry["origin"]).strip())
            if emitted:
                self.assertEqual(locations[origin]["source"], entry["origin"])
                self.assertEqual(entry["generated"], locations[origin]["generated"])
                generated = excerpt(emitted["code"].encode(), entry["generated"])
            else:
                self.assertIsNone(entry["generated"])
                generated = None

            i = indices.get(identity(target))
            self.assertEqual(entry["trace"], i)
            self.assertEqual(entry["budget"], q["budget"])
            self.assertIs(type(entry["work"]), int)
            self.assertTrue(0 <= entry["work"] <= q["budget"])
            if i is not None:
                self.assertGreaterEqual(entry["work"], work.get(step, 0))
                work[step] = entry["work"]
            conditions, term, status = [], None, "unattempted"
            if i is None:
                self.assertEqual(entry["work"], 0)
                if emitted:
                    self.assertIn(nodes[origin]["form"], {"application", "explicit", "logic"})
                    term = generated
            else:
                used.append(i)
                attempt = trace[i]
                for field in ("goal", "budget", "work"):
                    self.assertEqual(entry[field], attempt[field])
                if "error" in attempt:
                    self.assertEqual(attempt["error"], report["diagnostics"][0]["code"])
                    self.assertEqual(entry["blockedOn"], attempt.get("blockedOn"))
                    status = "failed"
                else:
                    links = attempt["links"]
                    root = links[attempt["root"]]
                    term = root["term"]
                    conditions = [links[j] for j in root["inputs"]]
                    if emitted:
                        self.assertIn(term, generated)
            if term is not None:
                self.assertTrue(term.strip())
                status = "checked" if checked else "candidate"
            self.assertEqual(entry["term"], term)
            self.assertEqual(entry["status"], status)
            self.assertEqual(entry["conditions"], conditions)
            self.assertEqual(entry["residual"], target["goal"] if term is None else None)
            if entry["blockedOn"] is not None:
                self.assertEqual(status, "failed")
                self.assertEqual(entry["blockedOn"][1], "Prop")
        self.assertEqual(used, list(range(len(trace))))
        self.assertEqual(result["work"], sum(work.values()))
        if emitted:
            derivations.DerivationTests().check_links(report)
        return entries

    def pending(self, q, report):
        self.assertEqual(report["state"], "pending", report["diagnostics"])
        self.assertEqual(report["diagnostics"], [])
        self.assertIsNotNone(report["emission"])
        return self.check_report(q, report)

    def withheld(self, q, report, code):
        self.assertEqual(report["diagnostics"][0]["code"], code)
        incomplete = code.startswith("derive.") or code == "proof.hole"
        self.assertEqual(report["state"], "incomplete" if incomplete else "rejected")
        for field in ("emission", "first", "second", "audit"):
            self.assertIsNone(report[field])
        entries = self.check_report(q, report)
        if code in {"derive.unresolved", "derive.exhausted"}:
            failed, = [e for e in entries if e["status"] == "failed"]
            self.assertEqual(report["diagnostics"][0]["offset"], failed["origin"][0])
            if code == "derive.exhausted":
                self.assertEqual(failed["work"], q["budget"])
        else:
            self.assertEqual(report["derivations"], [])
            if code.startswith("proof."):
                self.assertEqual(report["diagnostics"][0]["span"], entries[0]["origin"])
        return entries

    def check_premise(self, nodes, entry, goal, index):
        """Read the typed comparison back against the hand-written catalog premise."""
        case = METHODS[entry["name"]]

        def operand(value):
            op, domain, arg = value
            if op == "↑":
                self.assertEqual((case.domain, domain), ("ℕ", "ℝ"))
                return f"(↑{operand(arg)} : ℝ)"
            self.assertEqual(domain, case.domain)
            if op == "number":
                self.assertEqual(arg, "0")
                return arg
            self.assertEqual(op, "reference")
            self.assertIn(arg, entry["context"])
            self.assertEqual((nodes[arg]["role"], nodes[arg]["type"]), ("parameter", domain))
            return nodes[arg]["name"]

        relation, prop, left, right = goal
        self.assertEqual(prop, "Prop")
        self.assertEqual(f"{operand(left)} {relation} {operand(right)}", case.premises[index])

    def check_application(self, q, report, entry, method):
        self.assertEqual(entry["name"], method)
        self.assertEqual(excerpt(q["source"].encode(), entry["origin"]), method)
        self.assertGreater(entry["work"], 0)
        nodes = {n["id"]: n for n in report["resolution"]["mir"]["nodes"]}
        chosen = []
        for link in entry["conditions"]:
            key = link["source"]
            if key is not None:
                self.assertIn(key, entry["context"])
                self.assertEqual(link["goal"], entry["premises"][key])
                self.assertEqual(link["term"], f"«h{len(chosen)}»")
                self.check_premise(nodes, entry, link["goal"], len(chosen))
                chosen.append(nodes[key]["name"])
        self.assertEqual(chosen, [f"h{i}" for i in range(len(METHODS[method].premises))])

    def test_catalog_budget(self):
        queries = [request(method_source(m)) for m in METHODS]
        self.assertEqual(len(queries), 42)
        observed = invoke(queries)
        self.assertEqual(invoke(queries), observed)
        costs = []
        for method, q, r in zip(METHODS, queries, observed, strict=True):
            entry, = self.pending(q, r)
            self.check_application(q, r, entry, method)
            costs.append(entry["work"])
            print("N03 work", method, entry["work"])
        for budget, code in (
            (costs, None), ([n - 1 for n in costs], "derive.exhausted"),
            ([0] * 42, "derive.exhausted"), ([4096] * 42, None), ([4097] * 42, "derive.budget"),
        ):
            batch = [dict(q, budget=b) for q, b in zip(queries, budget, strict=True)]
            results = invoke(batch)
            self.assertEqual(invoke(batch), results)
            for q, r, original in zip(batch, results, observed, strict=True):
                if code:
                    self.withheld(q, r, code)
                else:
                    entry, = self.pending(q, r)
                    before, = original["completion"]["entries"]
                    self.assertEqual(entry, dict(before, budget=q["budget"]))
                    self.assertEqual(r["emission"], original["emission"])

    def test_inapplicable(self):
        cases = list(inapplicable())
        self.assertEqual([m for m, _ in cases], list(METHODS))
        self.assertEqual(len(cases), 42)
        bad = [request(s) for _, s in cases]
        alternative = [request(s.replace("by " + m, "by automatic reasoning")) for m, s in cases]
        results = invoke(bad)
        self.assertEqual(results, invoke(bad))
        for (method, source), q, r, aq, ar in zip(
                cases, bad, results, alternative, invoke(alternative), strict=True):
            goal, = [line for line in source.splitlines() if line.startswith("  show ")]
            prior = "  show " + METHODS[method].goal
            self.assertNotEqual(goal, prior)
            self.assertEqual(source, method_source(method).replace(prior, goal))
            code = expected_error(method, "inapplicable")
            entry, = self.withheld(q, r, code)
            other, = self.pending(aq, ar)
            self.assertEqual(entry["name"], method)
            self.assertEqual(entry["goal"], other["goal"])
            self.assertEqual(entry["premises"], other["premises"])
            print("N03 inapplicable", method, code)

    def test_damaged_premises(self):
        cases = list(damaged())
        inventory = [(m, i, variant) for m, case in METHODS.items()
                     for i in range(len(case.premises)) for variant in ("missing", "wrong")]
        self.assertEqual(len(inventory), 58)
        self.assertEqual([c[:3] for c in cases], inventory)
        self.assertEqual(len({s for *_, s in cases}), 58)
        queries = [request(s) for *_, s in cases]
        automatic = [request(s.replace("by " + m, "by automatic reasoning")) for m, _, _, s in cases]
        results = invoke(queries)
        self.assertEqual(results, invoke(queries))
        for (method, i, variant, source), q, r, aq, ar in zip(
                cases, queries, results, automatic, invoke(automatic), strict=True):
            prefix = f"  assume h{i} : "
            line = prefix + METHODS[method].premises[i] + "\n"
            changed = [s for s in source.splitlines(keepends=True) if s.startswith(prefix)]
            self.assertEqual(len(changed), int(variant == "wrong"))
            self.assertNotIn(line, source)
            self.assertEqual(source, method_source(method).replace(line, "".join(changed)))
            code = expected_error(method, variant, i)
            entry, = self.withheld(q, r, code)
            self.assertEqual(entry["name"], method)
            self.withheld(aq, ar, "derive.unresolved")
            # Chain failure and pre-search rejection identify no unique subgoal.
            if method not in {"transitivity", "monotonicity of the successor"}:
                self.assertIsNotNone(entry["blockedOn"])
            if entry["blockedOn"] is not None:
                nodes = {n["id"]: n for n in r["resolution"]["mir"]["nodes"]}
                self.check_premise(nodes, entry, entry["blockedOn"], i)
            print("N03", variant, i, method, code)

        # Both operands can change. The catalog's unchanged second
        # operand uses reflexivity and would miss a dropped second input.
        source = ("lemma distinct\nlet x, y, z, w : ℝ\nassume left : x = y\n"
                  "assume right : z = w\nshow x + z = y + w\nproof\nby congruence\nend\n")
        complete, missing, wrong = queries = [
            request(source), request(source.replace("assume right : z = w\n", "")),
            request(source.replace("z = w", "z = y")),
        ]
        ok, absent, changed = invoke(queries)
        result, = self.pending(complete, ok)
        self.assertEqual([c["term"] for c in result["conditions"]], ["«left»", "«right»"])
        for q, r in [(missing, absent), (wrong, changed)]:
            failed, = self.withheld(q, r, "derive.unresolved")
            self.assertEqual(failed["blockedOn"], result["conditions"][1]["goal"])

    def test_explicit_and_guided(self):
        visible = "public " + CHOICE
        q = request(visible, "Visibility")
        report, = invoke([q])
        self.pending(q, report)
        self.assertEqual(report["completion"]["declarations"][0]["source"][0], 0)
        cases = [request(CHOICE, "Choice"), guided()]
        reports = invoke(cases)
        self.assertEqual(reports, invoke(cases))
        automatic, explicit = self.pending(cases[0], reports[0])
        self.assertEqual(automatic["term"], "«earlier»")
        earlier = automatic["context"][1]
        self.assertEqual(reports[0]["derivations"][0]["links"][0]["source"], earlier)
        self.assertEqual(explicit["term"], "«later»")
        self.assertIsNone(explicit["trace"])
        self.assertEqual(explicit["work"], 0)
        first, last = self.pending(cases[1], reports[1])
        self.assertEqual((first["name"], last["name"]), ("premise", "since"))
        self.assertEqual(first["step"], last["step"])
        self.assertEqual(first["goal"], ["<", "Prop", ["number", "ℝ", "0"], ["number", "ℝ", "1"]])
        condition, = last["conditions"]
        self.assertEqual(condition["source"], first["step"])
        self.assertEqual(condition["goal"], first["goal"])
        self.assertEqual(condition["term"], first["term"])
        self.assertGreater(last["work"], first["work"])
        self.assertEqual(reports[1]["completion"]["work"], last["work"])
        exact = dict(cases[1], budget=last["work"])
        short = dict(cases[1], budget=last["work"] - 1)
        success, failure = invoke([exact, short])
        self.pending(exact, success)
        attempted = self.withheld(short, failure, "derive.exhausted")
        self.assertEqual([row["status"] for row in attempted], ["candidate", "failed"])
        self.assertEqual(failure["completion"]["work"], short["budget"])

    def test_incomplete(self):
        hole = method_source("symmetry").replace("by symmetry", "by ?missing")
        malformed = "theorem broken\n  show\n"
        sources = [
            method_source("reflexivity").replace("result", "beforeFailure"),
            method_source("symmetry", reject=True),
            method_source("adding one").replace("result", "afterFailure"),
        ]
        cases = [request(hole), request(malformed), request("\n".join(sources))]
        reports = invoke(cases)
        self.assertEqual(reports, invoke(cases))
        open_step, = self.withheld(cases[0], reports[0], "proof.hole")
        self.assertEqual(open_step["status"], "unattempted")
        self.assertEqual(open_step["name"], "?missing")
        self.assertEqual(self.withheld(cases[1], reports[1], "syntax.invalid"), [])
        steps = self.withheld(cases[2], reports[2], "derive.unresolved")
        self.assertEqual([e["status"] for e in steps], ["candidate", "failed", "unattempted"])
        self.assertEqual([e["declaration"] for e in steps], ["beforeFailure", "result", "afterFailure"])

    def test_live_catalog(self):
        requests, expectations = [], []
        with LeanWorker(timeout=180) as worker:
            for i, (name, source, lean) in enumerate(derivations.grouped_catalog()):
                names = [f"catalog{k}" for k in range(7 * i, 7 * i + 7)]
                requests.append(request(source, name))
                expectations.append(derivations.reference(worker, lean, names))
            self.assertEqual(sum(len(r["declarations"]) for r in expectations), 42)
            self.assertEqual(len(requests), 6)
            requests.extend((request(CHOICE, "Choice"), guided()))
            expectations.append(derivations.reference(worker, CHOICE_LEAN, ["selected", "written"]))
            larger = verify(requests[-1]["source"], backend=worker)
            self.assertIs(larger["verified"], True, larger["diagnostics"])
            expectations.append(larger["lean"])

        methods = []
        for offset in range(0, len(requests), 2):
            batch = requests[offset:offset + 2]
            compiled = invoke(batch)
            checked = invoke(batch, "verify")
            for i, (q, r, draft) in enumerate(zip(batch, checked, compiled, strict=True), offset):
                replay.ExplicitTests().compare_report(r, expectations[i], q["source"], q["unit"])
                entries = self.check_report(q, r, checked=True)
                self.assertEqual(r["derivations"], draft["derivations"])
                self.assertEqual(r["emission"], draft["emission"])
                self.assertEqual(entries, [dict(e, status="checked") for e in self.pending(q, draft)])
                if i < 6:
                    self.assertEqual(len(entries), 7)
                    for e in entries:
                        method = list(METHODS)[len(methods)]
                        self.check_application(q, r, e, method)
                        methods.append(method)
                print("N03 checked", q["unit"], r["emission"]["names"])
        self.assertEqual(methods, list(METHODS))

        # Exhaustion cannot produce an accepted verdict even with a live worker.
        limits = [request(method_source("reflexivity"), budget=0), dict(guided(), budget=1)]
        for q, r in zip(limits, invoke(limits, "verify"), strict=True):
            self.withheld(q, r, "derive.exhausted")

    def test_rust_controls(self):
        cases = [
            "completion::tests::direct_conditions_keep_the_scoped_local_identity",
            "completion::tests::malformed_trace_or_origin_cannot_explain_a_proof",
            "completion::tests::missing_evidence_and_cancellation_withhold_credit",
            "completion::tests::syntax_failure_carries_no_invented_goal",
            "completion::tests::temporary_assumptions_do_not_escape_their_scope",
        ]
        replay.ExplicitTests().cargo_tests(("--lib", "--", "completion::tests::"), cases)
        for name in cases:
            print("N03 passed", name)
