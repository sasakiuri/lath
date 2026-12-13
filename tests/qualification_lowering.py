"""R02. Compare public Rust lowering with the source and judgment specifications."""

from collections import Counter
import json
import subprocess
import unittest

from tests import lowering_reference
from tests.qualification_mir import CASES, ROOT, examples, manuscript, select, targets
from tools.spec_mir import encode, export
from tools.spec_scope import check

BINARY = ROOT / "target/release/lath-preview"


class ReferenceTests(lowering_reference.ReferenceTests):
    """Run the overlapping v1 cases under the reviewed qualification IDs."""


def unique_fields(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate field in Rust output")
    return result


def example(name):
    return (ROOT / "examples" / f"{name}.lath").read_bytes().decode()


def composition_goal(graph):
    """The obligation retains the written positive((bump ∘ embed)(n))."""
    embed, bump, positive, _, image = select(graph, "declaration")
    n, _ = targets(graph, image, "binds")

    def ref(node):
        return "reference", node["type"], node["id"]

    composed = ("∘", "ℕ → ℝ", ref(bump), ref(embed))
    return "apply", "Prop", ref(positive), ("apply", "ℝ", composed, ref(n))


class LoweringTests(unittest.TestCase):
    def batch(self, documents):
        requests = [dict(unit=unit, source=source) for unit, source in documents]
        proc = subprocess.run(
            [BINARY, "resolve-batch"], input=encode(requests),
            capture_output=True, cwd=ROOT, timeout=60,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stderr, b"")
        reports = json.loads(proc.stdout, object_pairs_hook=unique_fields)
        self.assertIsInstance(reports, list)
        self.assertEqual(len(reports), len(requests))
        for (unit, source), report in zip(documents, reports):
            with self.subTest(unit=unit):
                self.check_report(report, source, unit)
        return reports

    def check_report(self, report, source, unit):
        self.assertIs(report["verified"], False)
        self.assertIsInstance(report["diagnostics"], list)
        self.assertIsInstance(report["obligations"], list)
        self.assertIs(report["complete"], not report["diagnostics"])

        # Compare ordered nodes, edges, byte ranges and token spellings. Canonical
        # JSON distinguishes a boolean from a numeric ID or coordinate.
        graph = report["mir"]
        expected = export(source, unit=unit)
        self.assertEqual(expected["errors"], [])
        self.assertEqual(graph.keys(), expected.keys())
        for field, value in expected.items():
            if isinstance(value, list):
                self.assertIsInstance(graph[field], list)
                self.assertEqual(len(graph[field]), len(value), field)
                for i, (actual, wanted) in enumerate(zip(graph[field], value)):
                    self.assertEqual(encode(actual), encode(wanted), f"{field}[{i}]")
            else:
                self.assertEqual(encode(graph[field]), encode(value), field)
        spans = {row["id"]: row["span"] for row in expected["syntax"]}
        for issue in report["diagnostics"]:
            self.assertIsInstance(issue["code"], str)
            self.assertTrue(issue["code"])
            start, end = spans[issue["origin"]]
            self.assertLess(start, end)
            self.assertEqual(encode(issue["span"]), encode([start, end]))

    def outcome(self, report, *codes):
        """Allow follow-on errors, but require every root cause and its multiplicity."""
        actual = Counter(issue["code"] for issue in report["diagnostics"])
        if codes:
            self.assertFalse(Counter(codes) - actual, actual)
        else:
            self.assertEqual(actual, {})

    def judgments(self, report, source):
        """S03 stops at the first error per declaration. Preserve its exact range."""
        expected = check(source)
        self.assertEqual(report["declarations"], [
            {key: row[key] for key in ("id", "name", "state", "dependencies")}
            for row in expected["declarations"]
        ])
        diagnostics = [(row["code"], row["span"]) for row in report["diagnostics"]]
        for row in expected["diagnostics"]:
            self.assertIn((row["code"], row["span"]), diagnostics)

    def controls(self, original, *mutants):
        documents = [("control", original)] + [(codes[0], text) for text, *codes in mutants]
        valid, *invalid = self.batch(documents)
        self.outcome(valid)
        self.judgments(valid, original)
        for (source, *codes), report in zip(mutants, invalid):
            with self.subTest(source=source, expected=codes):
                self.outcome(report, *codes)
                self.judgments(report, source)

    def test_public_graphs(self):
        groups = (list(examples()), list(lowering_reference.benchmarks()),
                  list(lowering_reference.holes()))
        self.assertEqual(tuple(map(len, groups)), (123, 7, 16))
        documents = [item for group in groups for item in group]
        self.assertEqual(len({name for name, _ in documents}), len(documents))
        reports = dict(zip((name for name, _ in documents), self.batch(documents)))
        for name, _ in groups[0] + groups[1]:
            if not name.endswith(":True"):
                with self.subTest(positive=name):
                    self.outcome(reports[name])
        for name in CASES:
            for mutate in (False, True):
                with self.subTest(judgment=name, mutate=mutate):
                    report = reports[f"case:{name}:{mutate}"]
                    self.assertIs(report["complete"], not mutate)
                    self.judgments(report, manuscript(name, mutate))
        for name, _ in groups[2]:
            with self.subTest(hole=name):
                self.outcome(reports[name], "proof.hole")

    def test_ambiguity_and_casts(self):
        equality = "lemma unique\nshow (0 : ℕ) = 0\nproof\nby reflexivity\nend"
        self.controls(equality, *[
            (equality.replace("(0 : ℕ) = 0", formula), "type.ambiguous")
            for formula in ("0 = 0", "0 < 1", "1 + 2 = 3", "1 * 1 = 1")
        ])
        self.controls(
            "define embed(n : ℕ) : ℝ = (↑n : ℝ)",
            ("define embed(n : ℕ) : ℝ = n", "type.mismatch"),
            ("define embed(n : ℝ) : ℝ = (↑n : ℝ)", "type.mismatch"),
            ("define embed(n : ℕ) : ℕ = (↑n : ℝ)", "type.mismatch"),
            ("define z : ℝ = (1 : ℕ)", "type.mismatch"),
            ("define A : Set ℝ = {x | (↑x : ℝ) < 1}", "type.mismatch"),
        )

    def test_capture(self):
        for quantifier, action in [("∀", "take n"), ("∃", "choose n = 0"), ("∃", "choose 0")]:
            with self.subTest(action=action):
                # The goal binder is still pending when the proof introduces n.
                source = (f"lemma t\nshow {quantifier} n : ℕ, n = n\nproof\n"
                          f"have prior : (0 : ℕ) = 0 by reflexivity\n{action}\nby reflexivity\nend")
                self.controls(source, (source.replace("have prior", "have n"), "scope.capture"))
        nested = ("lemma t\nshow ∀ x : ℕ, ∀ y : ℕ, x = x\nproof\ntake x\ntake y\n"
                  "have prior : y = y by reflexivity\nby reflexivity\nend")
        self.controls(
            nested,
            (nested.replace("∀ y", "∀ x").replace("take y", "take x")
             .replace("y = y", "x = x"), "scope.capture"),
            (nested.replace("have prior", "have y"), "scope.capture"),
        )
        larger = example("larger")
        self.controls(
            larger,
            (larger.replace("choose x + 1", "choose z = x + 1"), "proof.quantifier"),
            (larger.replace("choose x + 1", "choose (1 : ℕ)"), "type.mismatch"),
            (larger.replace("choose x + 1", "choose y = x"), "proof.chain_goal"),
        )

    def test_branches(self):
        split = example("split_bound")
        self.controls(
            split,
            (split.replace("by heq", "by hlt"), "scope.unbound"),
            (split.replace("by heq", "by hab"), "proof.reason_type_mismatch"),
            (split.replace("case equality heq", "case equality hab"), "scope.capture"),
            (split.replace("cases hab", "cases hbc"), "proof.cases"),
        )
        induction = example("step_bound")
        self.controls(
            induction,
            (induction.replace("0 ≤ 0", "k ≤ 0"), "scope.unbound"),
            (induction.replace("k + 1 ≤", "n + 1 ≤"), "scope.unbound"),
            (induction.replace("by monotonicity of the successor", "by ih"),
             "proof.reason_type_mismatch"),
            (induction.replace("take n", "take n\n  have used : n = n by reflexivity"),
             "proof.dependent_induction"),
            (induction.replace("n : ℕ", "n : ℝ"), "proof.induction"),
        )
        local = ("lemma local\nlet P : ℕ → Prop\nassume found : ∃ n : ℕ, P(n)\n"
                 "show ∃ m : ℕ, P(m)\nproof\nhave again : ∃ i : ℕ, P(i)\nproof\n"
                 "obtain x, localFact from found\nchoose x\nby localFact\nend\nby again\nend")
        self.controls(
            local,
            (local.replace("by again", "choose x\nby localFact"), "scope.unbound"),
            (local.replace("by again", "by localFact"), "scope.unbound"),
        )

    def test_declarations(self):
        prefix = "define f(x : ℕ) : ℝ = (↑x : ℝ)\n"
        use = "define y : ℝ = f(1)"
        self.controls(
            prefix + use,
            ("define f(x : ℕ) = f(x)", "scope.unbound"),
            (use + "\n" + prefix, "scope.unbound"),
            (prefix + prefix, "scope.duplicate"),
            (prefix.replace("(↑x : ℝ)", "x") + use, "type.mismatch", "proof.rejected_dependency"),
        )
        proof = "lemma t\nlet P, Q : Prop\nshow P → P\nproof\nassume h : P\nby h\nend"
        self.controls(
            proof,
            (proof.replace("h : P", "h : Q"), "proof.assumption"),
            (proof.replace("P → P", "P → Q"), "proof.reason_type_mismatch"),
        )
        claim = "show ∀ n : ℕ, n = n\n"
        first = "lemma first\n" + claim + "proof\ntake n\nby reflexivity\nend\n"
        users = ("lemma second\n" + claim + "proof\nby first\nend\n"
                 "theorem third\n" + claim + "proof\nby second\nend\n")
        self.controls(
            first + users,
            ("axiom first\n" + claim + "end\n" + users, "axiom.unapproved",
             "proof.rejected_dependency", "proof.rejected_dependency"),
            ("conjecture first\n" + claim + "end\n" + users, "proof.conjecture",
             "proof.rejected_dependency"),
            *[(first.replace("reflexivity", hole) + users, "proof.hole",
               "proof.incomplete_dependency", "proof.incomplete_dependency")
              for hole in ("?gap", "sorry", "admit")],
        )
        prior = ("lemma existsFact\nshow ∃ n : ℕ, n = n\nproof\nchoose n = 0\nby reflexivity\nend\n"
                 "lemma test\nshow ∃ m : ℕ, m = m\nproof\nobtain x, h from existsFact\n"
                 "choose x\nby h\nend")
        for source in (prior, prior.replace("choose x", "choose m = x")):
            self.controls(source)

    def test_obligations(self):
        chain = example("strict_bound")
        duplicate = chain.replace("by hab", "by ?gap").replace("by hbc", "by ?gap")
        self.controls(chain, (duplicate, "proof.duplicate_hole", "proof.hole", "proof.hole"))

        # Replace one reason at a time to ask S03 for its exact sequent. Compare
        # both the original obligation and the hole against that independent answer.
        documents = []
        probes = []
        for name in CASES:
            source = manuscript(name)
            documents.append((name, source))
            graph = export(source)
            for reason in select(graph, "reason"):
                start, end = targets(graph, reason, "origin")[0]["span"]
                raw = source.encode()
                masked = (raw[:start] + b"?missing" + raw[end:]).decode()
                unit = name + "/" + reason["id"]
                documents.append((unit, masked))
                expected, = check(masked)["obligations"]
                if name == "throughComposition":
                    # S03 expands definitions before checking, MIR keeps them.
                    expected["goal"] = composition_goal(graph)
                probes.append((name, unit, reason, expected))
        self.assertEqual(len(probes), 22)
        reports = dict(zip((name for name, _ in documents), self.batch(documents)))
        for name in CASES:
            graph = reports[name]["mir"]
            self.assertCountEqual(
                [row["reason"] for row in reports[name]["obligations"]],
                [row["id"] for row in select(graph, "reason")],
            )
        for name, unit, reason, expected in probes:
            with self.subTest(probe=unit):
                hole = reports[unit]
                self.outcome(hole, "proof.hole")
                diagnostic, = [d for d in hole["diagnostics"] if d["code"] == "proof.hole"]
                self.assertEqual(diagnostic["origin"], reason["origin"])
                for key, label in [(name, reason["value"]), (unit, "?missing")]:
                    actual, = [row for row in reports[key]["obligations"]
                               if row["step"] == expected["step"]]
                    wanted = dict(expected, name=label, reason=reason["id"])
                    self.assertEqual(encode({k: actual[k] for k in wanted}), encode(wanted))
                    arguments = targets(reports[key]["mir"], reason, "expression")
                    self.assertEqual(actual["arguments"], [
                        ["reference", arg["type"], arg["ref"]] for arg in arguments
                    ])

    def test_source_identity(self):
        source = manuscript("capture")
        revised = '-- ∀ 🧮\r\n\ttitle "A -- B"\r\n\r\n' + source.replace("\n", "  \r\n")
        snapshots = [source, revised, manuscript("capture", True), source]
        before, after, broken, replay = self.batch([("Main", text) for text in snapshots])
        self.outcome(before)
        self.outcome(after)
        self.outcome(broken, "scope.capture")
        self.assertEqual(encode(before), encode(replay))
        self.assertNotEqual(before["mir"]["revision"], after["mir"]["revision"])
        for kind in ("declaration", "binder", "expression", "step", "reason"):
            self.assertEqual(select(before["mir"], kind), select(after["mir"], kind))
        self.assertEqual(before["obligations"], after["obligations"])
