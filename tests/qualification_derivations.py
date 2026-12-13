"""N02 public method, normalization and logic checks against independent inputs."""

import json
import subprocess
import unittest

from lath.backend import ROOT, LeanWorker
from lath.verify import verify
from tests import qualification_explicit as replay
from tests.spec_catalog import lean_example
from tests.test_normalize import _EXAMPLES
from tools.spec_catalog import METHODS, method_source


PROBE = ROOT / "target/release/examples/derive_probe"
UNIT_TESTS = """
algebra::conditional_laws_retain_nested_evidence_and_budget
algebra::embeddings_require_both_images_and_the_exact_fact
algebra::identities_respect_direction_and_domain
algebra::scaling_checks_factor_sign_and_premise_order
algebra::strict_addition_requires_a_strict_link
chains::reversed_equalities_and_strict_links
chains::strict_and_weak_paths_remain_distinct
logic::cycles_and_exhaustion
logic::introductions_and_eliminations
logic::scoped_cases
normalize::limits_and_exhaustion
normalize::public_equalities
normalize::rejects_nonidentities
""".split()


def grouped_catalog():
    """Use each hand-written theorem exactly once. Only change its global name."""
    pairs = list(METHODS.items())
    assert len(pairs) == 42
    for start in range(0, len(pairs), 7):
        sources = []
        originals = ["import Mathlib.Data.Real.Basic\n"]
        for index, (method, case) in enumerate(pairs[start:start + 7], start):
            name = f"theorem catalog{index}"
            sources.append(method_source(method).replace("theorem result", name))
            originals.append(lean_example(case).replace("theorem result", name))
        yield f"Catalog{start}", "\n".join(sources), "\n".join(originals)


def normal_forms():
    for domain, title in (("ℕ", "Natural"), ("ℝ", "Real")):
        for start in range(0, len(_EXAMPLES), 8):
            source = "".join(
                f"theorem normal{i}\n  let x, y, z ∈ {domain}\n  show {left} = {right}\n"
                "proof\n  by algebraic normalization\nend\n"
                for i, (left, right) in enumerate(_EXAMPLES[start:start+8], start)
            )
            yield title + str(start), source


def invoke(inputs, mode="compile"):
    command = [PROBE, mode]
    raw = json.dumps(inputs, ensure_ascii=False).encode()
    result = subprocess.run(command, input=raw, cwd=ROOT, capture_output=True, timeout=900)
    if result.returncode or result.stderr:
        raise AssertionError((result.returncode, result.stderr))
    reports = json.loads(result.stdout, object_pairs_hook=replay.unique)
    if not isinstance(reports, list) or len(reports) != len(inputs):
        raise AssertionError("Missing or extra result")
    return reports


def request(source, name="Control", budget=512):
    return dict(source=source, unit=f"Derive.{name}", budget=budget)


def reference(worker, code, names):
    result = worker.request("verify", {"names": names, "code": code})
    if result["status"] != "accepted":
        raise AssertionError(result["diagnostics"])
    return result


class DerivationTests(unittest.TestCase):
    def check_links(self, report):
        obligations = report["resolution"]["obligations"]
        forms = {n["id"]: n["form"] for n in report["resolution"]["mir"]["nodes"]
                 if n["kind"] == "reason"}
        pending = [o for o in obligations
                   if o["reason"] is None or forms[o["reason"]] in {"method", "automatic"}]
        for o, d in zip(pending, report["derivations"], strict=True):
            for field in ("step", "reason", "name", "goal"):
                self.assertEqual(d[field], o[field])
            self.assertTrue(0 < d["work"] <= d["budget"])
            links = d["links"]
            self.assertTrue(links)
            self.assertEqual(d["root"], len(links)-1)
            self.assertEqual(links[-1]["goal"], d["reduced"])
            self.assertIn(links[-1]["term"], report["emission"]["code"])
            visited = set()
            for index, link in enumerate(links):
                self.assertTrue(link["term"].strip() and link["rule"].strip())
                self.assertEqual(link["goal"][1], "Prop")
                for prior in link["inputs"]:
                    self.assertTrue(0 <= prior < index)
                    self.assertIn(links[prior]["term"], link["term"])
                    visited.add(prior)
                if link["source"] is not None and link["source"] != d["step"]:
                    self.assertIn(link["source"], o["context"])
                    self.assertIn(link["source"], o["premises"])
            self.assertEqual(visited, set(range(len(links)-1)))
            if d["name"] == "since":
                self.assertTrue(any(links[i]["source"] == d["step"] for i in links[-1]["inputs"]))

    def test_constraints(self):
        self.assertEqual(len(METHODS), 42)
        valid = [request(method_source(m)) for m in METHODS]
        good = invoke(valid)
        self.assertEqual(good, invoke(valid))
        short = []
        for phrase, r, q in zip(METHODS, good, valid, strict=True):
            self.assertEqual(r["state"], "pending", (phrase, r["diagnostics"]))
            self.assertIs(r["verified"], False)
            self.check_links(r)
            step, = r["derivations"]
            self.assertEqual(step["name"], phrase)
            short.append(dict(q, budget=step["work"] - 1))
        for r in invoke(short):
            self.assertIs(r["verified"], False)
            self.assertEqual(r["state"], "incomplete")
            self.assertEqual(r["diagnostics"][0]["code"], "derive.exhausted")
            self.assertIsNone(r["emission"])
        bad = [request(method_source(m, reject=True)) for m in METHODS]
        reasons = {
            "reflexivity": "proof.reflexivity", "adding one": "proof.adding_one",
            "monotonicity of the successor": "proof.successor",
            "nonnegativity of natural numbers": "proof.natural",
        }
        for name, result in zip(METHODS, invoke(bad), strict=True):
            self.assertIs(result["verified"], False)
            self.assertIsNone(result["emission"])
            self.assertEqual(result["state"], "rejected" if name in reasons else "incomplete")
            self.assertEqual(result["diagnostics"][0]["code"],
                             reasons.get(name, "derive.unresolved"), name)
            print("N02 rejected or withheld", name)
        examples = [
            ("let x, y : ℝ\nassume h : x = y", "x = y", "by transitivity"),
            ("let x, y : ℝ\nassume h : x = y", "x = y", "by symmetry"),
            ("let x, y : ℝ\nassume h : x < y", "x ≤ y", "by transitivity"),
            ("let x : ℝ", "x < x + 1", "since x = x\nx < x + 1\ntherefore x < x + 1"),
            ("let P, Q : Prop\nassume either : P ∨ Q", "P", "by automatic reasoning"),
            ("let P, Q : Prop\nassume loop : P → P", "P", "by automatic reasoning"),
            ("let x, y, z : ℝ\nassume h : x < y\nassume a : y ≤ z\nassume b : z ≤ y",
             "x < y", "by transitivity"),
            ("let x, y : ℝ\nassume strict : x < y", "x < y", "since x < y\nx < y\ntherefore x < y"),
            ("let x, u, v : ℝ\nassume hu : 0 < u\nassume hv : 0 < v", "x < x + u * v",
             "since 0 < u\nx < x + u * v\ntherefore x < x + u * v"),
            ("let P, Q, R : Prop\nassume either : P ∨ Q\nassume left : P → R", "R",
             "by automatic reasoning"),
            ("let P, Q : Prop\nassume send : P → Q\nassume back : Q → P", "P",
             "by automatic reasoning"),
        ]
        controls = [request(f"lemma control\n{ctx}\nshow {goal}\nproof\n{body}\nend\n")
                    for ctx, goal, body in examples]
        for r in invoke(controls):
            self.assertEqual(r["state"], "incomplete", r["diagnostics"])
            self.assertEqual(r["diagnostics"][0]["code"], "derive.unresolved")
            self.assertIsNone(r["emission"])

        depth = " * ".join(["u"] * 10)
        source = (f"lemma depth\nlet u : ℝ\nassume hu : 0 < u\nshow 0 < {depth}\n"
                  "proof\nby positivity of a product\nend\n")
        result, = invoke([request(source)])
        self.assertIsNone(result["emission"])
        self.assertEqual(result["diagnostics"][0]["code"], "derive.depth")

    def check_reference(self, cases, expected):
        requests = [request(src, name) for name, src in cases]
        # Avoid retaining several large dependency closures in memory.
        for start in range(0, len(cases), 2):
            part = requests[start:start+2]
            actual = invoke(part, "verify")
            for i, (q, report) in enumerate(zip(part, actual, strict=True), start):
                with self.subTest(unit=q["unit"]):
                    replay.ExplicitTests().compare_report(
                        report, expected[i], q["source"], q["unit"])
                    self.check_links(report)
                    print("N02 matched", q["unit"], len(expected[i]["declarations"]))

    def test_live_catalog(self):
        cases, expected = [], []
        with LeanWorker(timeout=180) as worker:
            for i, (name, src, code) in enumerate(grouped_catalog()):
                names = [f"catalog{k}" for k in range(7*i, 7*i+7)]
                expected.append(reference(worker, code, names))
                cases.append((name, src))
        self.assertEqual(sum(len(r["declarations"]) for r in expected), 42)
        self.check_reference(cases, expected)

    def test_logical_inference(self):
        files = ROOT / "crates/lath/examples/derive"
        src = (files / "logic.lath").read_text(encoding="utf-8")
        code = (files / "logic.lean").read_text(encoding="utf-8")
        names = [line.split()[1] for line in code.splitlines() if line.startswith("theorem ")]
        self.assertEqual(len(set(names)), 9)
        with LeanWorker(timeout=180) as worker:
            expected = reference(worker, "import Mathlib.Data.Real.Basic\n\n" + code, names)
        guided = """lemma useImplication
  let P, Q : Prop
  assume given : P
  assume other : Q
  assume send : P → Q
  show Q
proof
  since P
    Q
  therefore Q
end
"""
        original = """import Mathlib.Data.Real.Basic
theorem useImplication (P Q : Prop) (given : P) (other : Q) (send : P → Q) : Q := send given
"""
        with LeanWorker(timeout=180) as worker:
            guided_proof = reference(worker, original, ["useImplication"])
        self.check_reference([("AutoLogic", src), ("Guided", guided)], [expected, guided_proof])

    def test_normal_forms(self):
        self.assertEqual(len(_EXAMPLES), 16)
        cases = list(normal_forms())
        self.assertEqual(len(cases), 4)
        self.compare_python(cases)

    def compare_python(self, cases):
        expected = []
        with LeanWorker(timeout=180) as worker:
            for name, src in cases:
                report = verify(src, backend=worker)
                self.assertIs(report["verified"], True, (name, report["diagnostics"]))
                expected.append(report["lean"])
        self.check_reference(cases, expected)

    def test_premise_selection(self):
        # A direct transitivity application can consume a reflexive edge.
        # Longer endpoint cycles do not justify the same reading.
        source = """theorem keepBound
  let x, y ∈ ℝ
  assume h : x ≤ y
  assume terminal : y ≤ y
  show x ≤ y
proof
  by transitivity
end
theorem doubleUse
  let x ∈ ℝ
  assume hx : 0 ≤ x
  show 0 ≤ x * x
proof
  since 0 ≤ x
    0 ≤ x * x
  therefore 0 ≤ x * x
end
theorem guidedBound
  let x, a, b, d ∈ ℝ
  assume xa : x ≤ a
  assume ad : a ≤ d
  assume xb : x ≤ b
  assume bd : b ≤ d
  show x ≤ d
proof
  since b ≤ d
    x ≤ d
  therefore x ≤ d
end
theorem guidedAdd
  let a, b, c, d ∈ ℝ
  assume firstStrict : a < b
  assume firstWeak : a ≤ b
  assume second : c < d
  show a + c < b + d
proof
  since a ≤ b
    a + c < b + d
  therefore a + c < b + d
end
"""
        self.compare_python([("Selection", source)])

    def test_public_examples(self):
        base = ROOT / "examples/semantic"
        paths = sorted(base.glob("*.lath"))
        self.assertEqual([p.stem for p in paths], ["clearly", "larger", "maps", "methods", "reasoning"])
        self.compare_python([(p.stem, p.read_text(encoding="utf-8")) for p in paths])
        # Explicit introductions, elimination, specialization and witnesses
        # remain available through the same full assembly and replay path.
        paths = [ROOT / f"crates/lath/examples/explicit/{stem}.lath"
                 for stem in ("logic", "sets", "witnesses")]
        requests = [request(p.read_text(encoding="utf-8"), p.stem) for p in paths]
        for q, report in zip(requests, invoke(requests, "verify"), strict=True):
            self.assertIs(report["verified"], True, (q["unit"], report["diagnostics"]))
            self.assertIs(report["audit"]["audited"], True)
            self.assertIs(report["audit"]["comparison"]["corresponds"], True)
            self.check_links(report)
            for stage in ("first", "second"):
                result = report[stage]["result"]
                replay.check_inventory(self, result, report["audit"]["inventories"][stage])
            print("N02 replayed", q["unit"], report["emission"]["names"])

    def test_rust_engine(self):
        self.assertEqual(len(UNIT_TESTS), 13)
        names = ["derive::"+s.replace("::", "::tests::") for s in UNIT_TESTS]
        replay.ExplicitTests().cargo_tests(("--lib", "--", "derive::"), names)
