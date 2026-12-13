"""N01 public open goals and hand-written candidate expectations.

Only syntax identities come from the public MIR specification. No index data,
Rust answers or Lean search results supply a candidate, argument or premise.
"""

import hashlib
import json
from pathlib import Path
import subprocess
import unittest

from lath.terms import expr
from tests.search_cases import Application, Case, equality, goals, weak
from tools.spec_mir import export


ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "target/release/lath-preview"
LEAN = "leanprover/lean4:v4.19.0"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
BUDGET = 1024


BOTH = (
    "Eq.refl", "Eq.symm", "Eq.trans", "add_comm", "add_assoc", "add_zero",
    "zero_add", "mul_comm", "mul_assoc", "one_mul", "mul_one", "le_refl",
    "le_trans", "lt_trans", "le_of_lt", "le_antisymm", "add_le_add", "mul_nonneg",
    "Set.Subset.refl", "Set.Subset.trans",
)
ONCE = ("Nat.zero_le", "sq_nonneg", "And.intro", "Or.inl", "Or.inr", "Iff.intro")
NAMES = sorted(BOTH * 2 + ONCE)


def theorem_id(name, domain):
    index = NAMES.index(name)
    if name in BOTH and domain == "ℝ":
        index += 1
    return f"theorem:{name}:{index}"


def typed(text, domain, ids):
    """Interpret only the explicit fragment used in the hand-written answers."""
    if text.startswith("∀ "):
        binder, body = text.split(", ")
        if binder != f"∀ t : {domain}":
            raise ValueError(text)
        return ["∀", "Prop", ids["t"], domain, typed(body, domain, ids)]
    for op in ("↔", "→", "∨", "∧", "∈", "⊆", "=", "≤", "<"):
        marker = f" {op} "
        if marker in text:
            a, b = text.split(marker)
            return [op, "Prop", typed(a, domain, ids), typed(b, domain, ids)]
    if text in ("A", "B", "C"):
        return ["reference", f"Set {domain}", ids[text]]

    def arithmetic(node):
        if node.op == "number":
            return ["number", domain, node.value]
        if node.op == "name":
            return ["reference", domain, ids[node.value]]
        if node.op == "^" and node.args[1].value == "2":
            return ["^ 2", domain, arithmetic(node.args[0])]
        if node.op not in ("+", "*"):
            raise ValueError(node)
        return [node.op, domain, *(arithmetic(child) for child in node.args)]

    return arithmetic(expr(text))


def expected(case, ids):
    """Instantiate the explicit answers with the fixture's source identities."""
    rows = []
    for app in case.applications:
        local = app.name in ids
        subst = {ids[key] if local else key: typed(value, case.domain, ids)
                 for key, value in app.arguments.items()}
        prerequisites = [typed(p, case.domain, ids) for p in app.requires]
        evidence = [min((ids[f"h{i}"] for i, fact in enumerate(case.facts) if fact == p),
                        default=None) for p in app.requires]
        rows.append(dict(
            name=app.name,
            id=ids[app.name] if local else theorem_id(app.name, case.domain),
            kind="local" if local else "theorem",
            substitutions=subst,
            prerequisites=prerequisites,
            evidence=evidence,
            missing=[p for p, support in zip(prerequisites, evidence, strict=True) if support is None],
        ))
    rows.sort(key=lambda r: (
        len(r["missing"]), r["kind"] != "local", len(r["prerequisites"]), r["name"], r["id"],
        json.dumps(r["substitutions"], ensure_ascii=False, sort_keys=True),
    ))
    return [dict(rank=i, **row) for i, row in enumerate(rows, 1)]


def request(case, budget=BUDGET):
    return dict(unit="Public.Search", source=case.source(), budget=budget)


def unique_fields(fields):
    result = dict(fields)
    if len(result) != len(fields):
        raise ValueError("Duplicate key in search response")
    return result


class SearchTests(unittest.TestCase):
    maxDiff = 3000

    def execute(self, requests):
        process = subprocess.run(
            [BINARY, "search-batch"], input=json.dumps(requests, ensure_ascii=False).encode(),
            cwd=ROOT, capture_output=True, timeout=60,
        )
        self.assertEqual(process.returncode, 0, process.stderr)
        self.assertEqual(process.stderr, b"")
        return process.stdout

    def batch(self, requests):
        reports = json.loads(self.execute(requests), object_pairs_hook=unique_fields)
        self.assertIsInstance(reports, list)
        self.assertEqual(len(reports), len(requests))
        for item, report in zip(requests, reports, strict=True):
            self.assertIs(report["verified"], False)
            self.assertEqual(report["unit"], item["unit"])
            self.assertEqual(report["revision"], hashlib.sha256(item["source"].encode()).hexdigest())
            self.assertEqual((report["lean"], report["mathlib"]), (LEAN, MATHLIB))
            self.assertRegex(report["index"], r"^[a-f0-9]{64}$")
        return reports

    def check_case(self, case, report, budget=BUDGET, *, exhausted=False):
        self.assertEqual(report["diagnostics"], [])
        (goal,) = report["goals"]
        graph = export(case.source())
        self.assertEqual(graph["errors"], [])
        nodes = graph["nodes"]
        binders = [n for n in nodes if n["kind"] == "binder"]
        ids = {n["name"]: n["id"] for n in binders}
        (step,) = [n for n in nodes if n["kind"] == "step"]
        (reason,) = [n for n in nodes if n["kind"] == "reason"]
        start = case.source().encode().index(b"?goal")
        self.assertEqual(report["openHoles"], [
            dict(code="proof.hole", origin=reason["origin"], span=[start, start + len(b"?goal")]),
        ])
        self.assertEqual((goal["step"], goal["reason"], goal["name"]),
                         (step["id"], reason["id"], "?goal"))
        self.assertEqual(goal["context"], [n["id"] for n in binders if n["role"] != "quantifier"])
        self.assertEqual(goal["goal"], typed(case.goal, case.domain, ids))
        self.assertEqual(goal["premises"], {
            ids[f"h{i}"]: typed(text, case.domain, ids) for i, text in enumerate(case.facts)
        })
        self.assertIs(type(goal["work"]), int)
        self.assertEqual(goal["budget"], budget)
        self.assertLessEqual(goal["work"], budget)
        if exhausted:
            self.assertEqual(goal["work"], budget)
            self.assertEqual(goal["diagnostics"], [{"code": "search.exhausted"}])
            self.assertEqual(goal["candidates"], [])
            return
        self.assertGreater(goal["work"], 0)
        want = expected(case, ids)
        self.assertEqual(goal["diagnostics"], [] if want else [{"code": "search.no_match"}])
        self.assertEqual(goal["candidates"], want)
        for candidate in goal["candidates"]:
            self.assertIs(type(candidate["rank"]), int)

    def test_public_goals(self):
        cases = list(goals())
        self.assertEqual(len(cases), 50)
        self.assertEqual(len({(c.domain, c.goal) for c in cases}), 50)
        reports = self.batch([request(case) for case in cases])
        covered = set()
        for case, report in zip(cases, reports, strict=True):
            with self.subTest(domain=case.domain, goal=case.goal):
                self.assertTrue(case.applications)
                self.check_case(case, report)
                covered.update(c["id"] for c in report["goals"][0]["candidates"]
                               if c["kind"] == "theorem")
        self.assertEqual(covered, {f"theorem:{name}:{i}" for i, name in enumerate(NAMES)})

    def test_three_processes(self):
        requests = [request(case) for case in goals()]
        self.assertEqual(len(requests), 50)
        # Include all identities, work counters, tied candidates and diagnostics
        # in the comparison, before decoding or reordering any object fields.
        a, b, c = (self.execute(requests) for _ in range(3))
        self.assertEqual(len(json.loads(a, object_pairs_hook=unique_fields)), 50)
        self.assertEqual(a, b)
        self.assertEqual(b, c)

    def test_lean_signatures(self):
        from tests.index_signatures import verify_signatures

        self.assertEqual(len(NAMES), 46)
        self.assertEqual(verify_signatures(), NAMES)

    def test_budgets(self):
        # Bucket lookup costs one. Each direct local fact costs one comparison
        # and one result. No arithmetic rules share this membership head.
        two = Case("ℕ", "x ∈ A", (Application("h0", {}), Application("h1", {})),
                   ("x ∈ A", "x ∈ A"))
        empty = Case("ℕ", "x ∈ A", ())
        budgets = [0, 1, 2, 3, 4, 5, 6, 4096]
        requests = [request(two, b) for b in budgets] + [request(empty, 1)]
        first = self.batch(requests)
        self.assertEqual(first, self.batch(requests))
        for budget, report in zip(budgets, first[:-1], strict=True):
            with self.subTest(budget=budget):
                self.check_case(two, report, budget, exhausted=budget < 5)
                self.assertEqual(report["goals"][0]["work"], min(5, budget))
        self.check_case(empty, first[-1], 1)

        # Never accept caller-provided proof state or an out-of-range limit.
        for change in ({"budget": -1}, {"budget": 4097}, {"budget": True},
                       {"premises": {}}, {"verified": True}, {"goal": []}):
            with self.subTest(change=change):
                proc = subprocess.run(
                    [BINARY, "search-batch"], cwd=ROOT, timeout=20, capture_output=True,
                    input=json.dumps([{**request(two), **change}]).encode(),
                )
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("error", json.loads(proc.stdout))

    def test_negative_controls(self):
        local = Case("ℝ", "x ∈ A", (Application("h0", {}),), ("x ∈ A",))
        cases = [
            local,
            Case("ℝ", "x ∈ A", (), ("y ∈ A", "x ∈ B", "y ∈ B → x ∈ B")),
            Case("ℕ", "x < x", ()),
            Case("ℝ", "x < z", ()),  # No evidence fixes the intermediate variable.
            equality("ℕ", "x + y = y + z"),  # Repeated pattern variable changed.
            weak("ℕ", "0 ≤ x ^ 2", Application("Nat.zero_le", dict(a="x ^ 2"))),
            weak("ℝ", "0 ≤ x"),  # No Nat.zero_le at the real structure.
            weak("ℝ", "x ≤ y", facts=("y < x",)),  # Reversed evidence cannot discharge x < y.
            Case("ℝ", "x < z", (
                Application("lt_trans", dict(a="x", b="y", c="z"), ("x < y", "y < z")),
                Application("lt_trans", dict(a="x", b="w", c="z"), ("x < w", "w < z")),
            ), ("x < y", "x < w", "w < z", "y < z")),
            equality("ℝ", "x = x", Application("h0", {}), Application("Eq.refl", dict(a="x")),
                     Application("Eq.trans", dict(a="x", b="x", c="x"), ("x = x", "x = x")),
                     facts=("x = x",)),
            local,
        ]
        reports = self.batch([request(case) for case in cases])
        self.assertEqual(reports[0], reports[-1])
        for case, report in zip(cases, reports, strict=True):
            with self.subTest(domain=case.domain, goal=case.goal):
                self.check_case(case, report)

        source = Case("ℝ", "x ∈ A", ()).source()
        broken = [
            ("scope.capture", source.replace("x, y", "x, x")),
            ("scope.unbound", source.replace("x ∈ A", "unknown ∈ A")),
            ("type.mismatch", source.replace("Set ℝ", "Set ℕ")),
            ("type.ambiguous", source.replace("show x ∈ A", "let t : ℕ\n  show 0 < 1")),
        ]
        reports = self.batch([dict(request(local), source=s) for _, s in broken])
        for (code, _), report in zip(broken, reports, strict=True):
            with self.subTest(code=code):
                self.assertIn(code, [d["code"] for d in report["diagnostics"]])
                self.assertEqual(report["goals"], [])

    def test_pending_evidence(self):
        def search(source):
            graph = export(source)
            self.assertEqual(graph["errors"], [])
            ids = {n["name"]: n["id"] for n in graph["nodes"]
                   if n["kind"] in ("binder", "declaration")}
            report, = self.batch([dict(unit="Pending", source=source, budget=BUDGET)])
            self.assertEqual(report["diagnostics"], [])
            return ids, report["goals"]

        def check(goal, available, deferred):
            self.assertEqual(goal["premises"], available)
            self.assertEqual(goal.get("deferredPremises"), deferred)
            for row in goal["candidates"]:
                if row["kind"] == "local":
                    self.assertIn(row["id"], available)
                for witness in row["evidence"]:
                    if witness is not None:
                        self.assertIn(witness, available)

        def no_match(goal):
            self.assertEqual(goal["candidates"], [])
            self.assertEqual(goal["diagnostics"], [{"code": "search.no_match"}])

        # A method or named Lean expression is only a request for a proof.
        # It cannot make the false goal available to itself or a later step.
        header = "lemma test\nlet x, y ∈ ℕ\n"
        for reason in ("automatic reasoning", "transitivity", "Lean le_refl x"):
            with self.subTest(reason=reason):
                source = (header + "show x < x\nproof\n"
                          f"have pending : x < x by {reason}\nby ?goal\nend\n")
                ids, (first, final) = search(source)
                no_match(first)
                check(final, {}, {ids["pending"]: typed("x < x", "ℕ", ids)})
                no_match(final)

        # Neither a pending fact nor its direct copy constitutes evidence
        # for le_of_lt. A genuine assumption of the same type remains usable.
        for assumed in (False, True):
            with self.subTest(assumed=assumed):
                assumption = "assume actual : x < y\n" if assumed else ""
                source = (header + assumption + "show x ≤ y\nproof\n"
                          "have pending : x < y by Lean le_refl x\n"
                          "have relay : x < y by pending\nby ?goal\nend\n")
                ids, (_, middle, final) = search(source)
                prop = typed("x < y", "ℕ", ids)
                available = {ids["actual"]: prop} if assumed else {}
                check(middle, available, {ids["pending"]: prop})
                check(final, available, {ids["pending"]: prop, ids["relay"]: prop})
                row, = final["candidates"]
                self.assertEqual(row["name"], "le_of_lt")
                self.assertEqual(row["prerequisites"], [prop])
                self.assertEqual(row["evidence"], [ids.get("actual")])
                self.assertEqual(row["missing"], [] if assumed else [prop])

        prior = ("lemma pending\nshow (1 : ℕ) < 0\nproof\nby automatic reasoning\nend\n"
                 "lemma next\nshow (1 : ℕ) < 0\nproof\nby ?goal\nend\n")
        with self.subTest(source="previous declaration"):
            ids, (first, final) = search(prior)
            no_match(first)
            check(final, {}, {ids["pending"]: typed("1 < 0", "ℕ", ids)})
            no_match(final)

        # Derived facts inherit availability from their source. A branch
        # hypothesis must stay in its own branch, even when it is deferred.
        for assumed in (False, True):
            with self.subTest(source="cases", assumed=assumed):
                setup = ("show x ≤ y → x < y\nproof\nassume edge : x ≤ y\n" if assumed else
                         "show x < y\nproof\nhave edge : x ≤ y by automatic reasoning\n")
                ids, goals = search(header + setup + "cases edge\ncase strict inequality lt\n"
                                    "by ?strict\ncase equality eq\nby ?equal\nend\n")
                strict, equal = goals[-2:]
                for goal, name, text in ((strict, "lt", "x < y"), (equal, "eq", "x = y")):
                    facts = {ids["edge"]: typed("x ≤ y", "ℕ", ids), ids[name]: typed(text, "ℕ", ids)}
                    check(goal, facts if assumed else {}, {} if assumed else facts)
                if assumed:
                    self.assertEqual(strict["candidates"][0]["id"], ids["lt"])
                else:
                    no_match(strict)
                no_match(equal)
            with self.subTest(source="obtain", assumed=assumed):
                prop = "∃ n : ℕ, n < n"
                assumption = f"assume found : {prop}\n" if assumed else ""
                fact = "" if assumed else f"have found : {prop} by automatic reasoning\n"
                ids, goals = search("lemma test\n" + assumption + "show ∃ m : ℕ, m < m\nproof\n"
                                    + fact + "obtain k, hk from found\nchoose k\nby ?goal\nend\n")
                facts = {ids["found"]: ["∃", "Prop", ids["n"], "ℕ", typed("n < n", "ℕ", ids)],
                         ids["hk"]: typed("k < k", "ℕ", ids)}
                check(goals[-1], facts if assumed else {}, {} if assumed else facts)
                if assumed:
                    self.assertEqual(goals[-1]["candidates"][0]["id"], ids["hk"])
                else:
                    no_match(goals[-1])
