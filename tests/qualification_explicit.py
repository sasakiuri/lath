"""R04 public replay against the Python compiler and separately stored Lean inputs."""

from copy import deepcopy
from hashlib import sha256
import json
import subprocess
import unittest

from benchmarks.completion import sources
from lath.backend import ALLOWED, ROOT, LeanWorker, checked_result
from lath.verify import verify
from tests.test_check import BOUND, DEPENDENT
from tests.test_reasons import direct


PROBE = ROOT / "target/release/examples/explicit_probe"
EXAMPLES = ("successor", "larger", "strict_bound", "split_bound", "step_bound")
UNIT_TESTS = """
    blocks::tests::follows_written_calculations
    blocks::tests::keeps_branch_evidence
    blocks::tests::preserves_witness_scope
    blocks::tests::quantified_directions
    blocks::tests::rejects_search
    emit::tests::absent_context_and_missing_origins_block_emission
    emit::tests::branches_and_multiline_steps_keep_all_children_inside_their_ranges
    emit::tests::definition_and_explicit_claim_share_exact_typed_endpoints
    reasons::tests::checked_method_premises
    reasons::tests::nested_legacy_applications
    reasons::tests::rejects_open_or_damaged_reasons
    reasons::tests::retains_argument_order_and_binding
    tests::clean_replay_requires_proof_and_dependencies
    tests::kernel_locations_follow_unicode_and_smallest_owner
    tests::preserves_source_identity_and_withholds_draft_status
    tests::rejects_unwritten_argument_casts
    tests::restricts_library_references_to_their_argument_positions
""".split()
OUTCOMES = {
    "verified": """
        larger split_bound step_bound strict_bound successor logic sets witnesses
        algebra alternate_choice
    """,
    "rejected": """
        wrong_premise reversed_subset escaped_branch changed_witness early_witness
        swapped_pair wrong_part wrong_direction wrong_choice wrong_contradiction
        wrong_induction chain_gap changed_body wrong_application unknown_name
        capture unapproved_axiom command ambiguous_argument
    """,
    "incomplete": "named_hole sorry admit unfinished_dependency",
}


def applications():
    """The transitivity, earlier lemma and mixed-relation controls of tests.lean_reasons."""
    result = BOUND + direct("strict_bound a b c hab hbc").replace(
        "theorem strict_bound", "theorem reuse"
    )
    for i, (left, right, conclusion, head) in enumerate((
        ("≤", "<", "<", "lt_of_le_of_lt"),
        ("<", "≤", "<", "lt_of_lt_of_le"),
        ("<", "<", "<", "lt_trans"),
        ("≤", "≤", "≤", "le_trans"),
        ("=", "=", "=", "Eq.trans"),
    )):
        result += f"""theorem join{i}
  let x, y, z ∈ ℝ
  assume p : x {left} y
  assume q : y {right} z
  show x {conclusion} z
proof
  calc
    x {conclusion} z by {head} p q
end
"""
    return result + """theorem mixed
  let x, y, z ∈ ℝ
  assume p : y = x
  assume q : y < z
  show x < z + 1
proof
  calc
    x = x by rfl
      = y by Eq.symm p
      ≤ y by le_refl y
      ≤ z by le_of_lt q
      < z + 1 by lt_add_one z
      = z + 1 by rfl
end
"""


def manuscripts():
    """Fix the shared explicit fragment before running either compiler."""
    names = (*EXAMPLES, "swap_add", "group_mul", "expand_square", "distribute", "join_strict")
    for name, source in zip(names, sources(), strict=True):
        yield "explicit/" + name, source
    for name in EXAMPLES:
        yield "examples/" + name, (ROOT / f"examples/{name}.lath").read_bytes().decode()
    for name in ("sandwich", "two_steps"):
        yield "benchmarks/" + name, (ROOT / f"benchmarks/{name}.lath").read_bytes().decode()
    # Explicit embeddings in both directions from tests.test_shortcuts.
    for op, lemma in (("<", "Nat.cast_lt"), ("≤", "Nat.cast_le"), ("=", "Nat.cast_inj")):
        natural = f"n {op} m + 1"
        real = f"(↑n : ℝ) {op} (↑(m + 1) : ℝ)"
        for side, fact, goal in (("mpr", natural, real), ("mp", real, natural)):
            yield f"{lemma}.{side}", (
                f"theorem lift_bound\n  let n, m ∈ ℕ\n  assume h : {fact}\n  show {goal}\n"
                f"proof\n  calculation\n    {goal}  by {lemma}.{side} h\nend\n"
            )
    # Both names are exported projections of MulZeroClass. They do not
    # denote top-level constants under explicit root qualification.
    for domain in ("ℕ", "ℝ"):
        for side, head in (("x * 0", "mul_zero"), ("0 * x", "zero_mul")):
            yield f"{head}/{domain}", (
                f"theorem zeroProduct\n  let x ∈ {domain}\n  show {side} = 0\n"
                f"proof\n  by Lean {head} x\nend\n"
            )
    yield "dependent", DEPENDENT
    yield "applications", applications()
    yield "lifted_definition", "define twiceReal(x : ℝ) = 2 * x\n"


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate JSON field")
    return result


def core(graph, instances):
    """Hash the ordered Core tree independently of node sharing and binder spelling.

    checked_result first checks scope, graph reachability, node shapes, imports,
    universes and the instance list. Keep every operand and annotation in the key.
    """
    edges = {
        "lambda": ("domain", "body"), "forall": ("domain", "body"),
        "let": ("type", "value", "body"), "app": ("function", "argument"),
        "proj": ("structure",),
    }
    nodes = []
    for index, node in enumerate(graph["nodes"]):
        record = dict(node)
        if node["kind"] in ("lambda", "forall", "let"):
            del record["name"]
        for edge in edges.get(node["kind"], ()):
            record[edge] = nodes[node[edge]]
        serialized = json.dumps([index in instances, record], sort_keys=True, allow_nan=False)
        nodes.append(sha256(serialized.encode()).hexdigest())
    return nodes[graph["root"]]


def compare_declaration(test, expected, actual):
    for key in ("name", "kind", "levelParams", "imports", "axioms", "dependencies"):
        test.assertEqual(actual[key], expected[key], (expected["name"], key))
    test.assertEqual(actual.get("owner"), expected.get("owner"))
    for field in ("typeExpr", "bodyExpr"):
        test.assertEqual(core(actual[field], actual["instances"][field]),
                         core(expected[field], expected["instances"][field]),
                         (expected["name"], field))


def check_inventory(test, result, inventory):
    """Independently walk the reported dependency graph from all local roots."""
    rows = result["closure"]
    graph = {r["name"]: r for r in rows}
    test.assertEqual([r["name"] for r in rows], sorted(graph))
    test.assertNotIn("sorryAx", graph)
    roots = result["declarations"] + result["auxiliaryEvidence"]
    test.assertCountEqual(inventory, [r["name"] for r in roots])
    reached = set()
    for root in roots:
        name = root["name"]
        test.assertEqual(graph[name]["kind"], root["kind"])
        direct = set(root["dependencies"])
        for field in ("typeExpr", "bodyExpr"):
            direct.update(n["name"] for n in root[field]["nodes"] if n["kind"] == "proj")
        test.assertEqual(graph[name]["dependencies"], sorted(direct))
        seen = set()
        pending = list(direct)
        while pending:
            key = pending.pop()
            if key not in seen:
                seen.add(key)
                pending.extend(graph[key]["dependencies"])
        test.assertNotIn(name, seen)
        actual_axioms = sorted(k for k in seen if graph[k]["kind"] == "axiom")
        test.assertEqual(actual_axioms, root["axioms"])
        test.assertEqual(inventory[name], dict(axioms=actual_axioms, dependencies=sorted(seen)))
        reached.add(name)
        reached.update(seen)
    test.assertTrue(reached == graph.keys(), "Unreachable dependency")


class ExplicitTests(unittest.TestCase):
    def cargo_tests(self, args, cases):
        process = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--features", "qualification",
             *args, "--test-threads=1", "--show-output"],
            cwd=ROOT, capture_output=True, text=True, timeout=900,
        )
        self.assertEqual(process.returncode, 0, process.stderr + process.stdout)
        lines = process.stdout.splitlines()
        self.assertCountEqual(
            [s for s in lines if s.startswith("test ") and " ... " in s],
            [f"test {case} ... ok" for case in cases],
        )
        self.assertIn(f"{len(cases)} passed; 0 failed; 0 ignored", process.stdout)
        return lines

    def test_rust_controls(self):
        self.assertEqual(len(set(UNIT_TESTS)), 17)
        self.cargo_tests(("--lib", "--", "explicit::"), [f"explicit::{c}" for c in UNIT_TESTS])
        lines = self.cargo_tests(("--test", "explicit", "--"),
                                 ("public_sources_and_origin_maps", "explicit_proofs_and_rejections"))
        observed = [s for s in lines if s.startswith("R04 ")]
        expected = [f"R04 {name} {status}" for status, ids in OUTCOMES.items() for name in ids.split()]
        self.assertEqual(len(expected), 33)
        self.assertCountEqual(observed, expected)
        print(*observed, sep="\n")

    def test_comparison_controls(self):
        # Structural probes only. No synthetic declaration is treated as verified.
        graph = dict(root=5, nodes=[
            dict(kind="const", name="Nat", levels=[]),
            dict(kind="const", name="Nat.cast", levels=["zero"]),
            dict(kind="const", name="Real.instNatCast", levels=[]),
            dict(kind="app", function=1, argument=2, binderInfo="Lean.BinderInfo.instImplicit"),
            dict(kind="app", function=3, argument=0, binderInfo="Lean.BinderInfo.default"),
            dict(kind="forall", name="x", domain=0, body=4, binderInfo="Lean.BinderInfo.default"),
        ])
        expected = core(graph, [3])
        same = deepcopy(graph)
        same["nodes"][5]["name"] = "renamed"
        self.assertEqual(core(same, [3]), expected)
        same["nodes"].insert(5, dict(graph["nodes"][0]))
        same["root"] += 1
        same["nodes"][-1]["domain"] = 5
        self.assertEqual(core(same, [3]), expected)
        self.assertNotEqual(core(graph, []), expected)
        for pos, field, replacement in (
            (0, "name", "Real"), (1, "name", "Other.cast"), (1, "levels", [{"succ": "zero"}]),
            (2, "name", "Other.instNatCast"), (3, "argument", 0), (4, "function", 1),
            (5, "binderInfo", "Lean.BinderInfo.implicit"), (5, "domain", 1),
        ):
            with self.subTest(node=pos, field=field):
                changed = deepcopy(graph)
                changed["nodes"][pos][field] = replacement
                self.assertNotEqual(core(changed, [3]), expected)

        # Selecting the other argument changes the body, even when both
        # arguments have the same type.
        expression = dict(root=3, nodes=[
            dict(kind="const", name="Nat", levels=[]),
            dict(kind="bvar", index=1),
            dict(kind="lambda", name="y", domain=0, body=1, binderInfo="Lean.BinderInfo.default"),
            dict(kind="lambda", name="x", domain=0, body=2, binderInfo="Lean.BinderInfo.default"),
        ])
        other = deepcopy(expression)
        other["nodes"][1]["index"] = 0
        self.assertNotEqual(core(expression, []), core(other, []))

    def test_public_equivalence(self):
        fixtures = list(manuscripts())
        self.assertEqual(len(fixtures), 30)
        self.assertEqual(len(dict(fixtures)), 30)
        self.assertEqual(len({source for _, source in fixtures}), 30)
        files = {p.stem for p in (ROOT / "benchmarks/fixtures/explicit").glob("*.lath")}
        self.assertEqual(files, set(EXAMPLES))
        for name in EXAMPLES:
            path = ROOT / f"benchmarks/fixtures/explicit/{name}.lath"
            self.assertEqual(dict(fixtures)["explicit/" + name].encode(), path.read_bytes())

        # Independent reference inputs include the five paired example files
        # and both public language arms from the historical arithmetic pilot.
        pilot = json.loads((ROOT / "benchmarks/pilot.json").read_bytes())["answers"]
        names = {"strict_bound", "larger", "sandwich", "two_steps"}
        self.assertEqual(set(pilot["lath"]), names)
        self.assertEqual(set(pilot["lean"]), names)
        references = {}
        with LeanWorker(timeout=180) as worker:
            for name, source in fixtures:
                report = verify(source, backend=worker)
                self.assertIs(report["verified"], True, (name, report["diagnostics"]))
                references[name] = report["lean"]
            for name in EXAMPLES:
                key = "examples/" + name
                lean = (ROOT / f"{key}.lean").read_bytes().decode()
                self.compare_original(worker, lean, dict(fixtures)[key], references[key])
            for name in sorted(names):
                key = ("explicit/" if name in EXAMPLES else "benchmarks/") + name
                lath, = pilot["lath"][name]
                lean, = pilot["lean"][name]
                self.assertEqual(lath["source"], dict(fixtures)[key])
                self.compare_original(worker, lean["source"], lath["source"], references[key])

        # The Rust executable receives only manuscripts. No expected result,
        # proof script, claim override or Python service is available as input.
        body = json.dumps([source for _, source in fixtures], ensure_ascii=False).encode()
        proc = subprocess.run([PROBE], cwd=ROOT, input=body, capture_output=True, timeout=900)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stderr, b"")
        reports = json.loads(proc.stdout, object_pairs_hook=unique)
        self.assertIsInstance(reports, list)
        self.assertEqual(len(reports), len(fixtures))
        for i, ((name, source), report) in enumerate(zip(fixtures, reports, strict=True)):
            with self.subTest(manuscript=name):
                self.compare_report(report, references[name], source, f"Public.Explicit{i}")
                print(f"R04 {name} matched")

    def compare_original(self, worker, lean, source, expected):
        original = verify(lean, lean=True, against=source, baseline_lean=False, backend=worker)
        self.assertIs(original["verified"], True, original["diagnostics"])
        self.compare_result(expected, original["lean"])

    def compare_result(self, expected, actual):
        for key in ("axioms", "unapproved", "auxiliaries"):
            self.assertEqual(actual[key], expected[key], key)
        for kind in ("declarations", "auxiliaryEvidence"):
            for before, after in zip(expected[kind], actual[kind], strict=True):
                compare_declaration(self, before, after)

    def check_claim(self, before, target):
        # Compare all copies of the proposition with the hand-authored or
        # reference theorem. The carrier cannot establish the proposition.
        self.assertEqual(before["kind"], "theorem")
        for key in ("name", "levelParams", "imports"):
            self.assertEqual(target[key], before[key])
        expected = core(before["typeExpr"], before["instances"]["typeExpr"])
        for field, kind in (("typeExpr", "forall"), ("bodyExpr", "lambda")):
            graph = target[field]
            root = graph["nodes"][graph["root"]]
            self.assertEqual((root["kind"], root["binderInfo"]),
                             (kind, "Lean.BinderInfo.default"))
            for edge in ("domain", "body"):
                if kind == "lambda" and edge == "body":
                    self.assertEqual(graph["nodes"][root[edge]], {"kind": "bvar", "index": 0})
                else:
                    self.assertEqual(expected, core(dict(graph, root=root[edge]),
                                                    target["instances"][field]))

    def compare_report(self, report, expected, source, unit):
        self.assertEqual(report["baseline"]["version"], 2)
        self.assertEqual(report["audit"]["comparison"]["version"], 2)
        self.assertIs(report["verified"], True, report["diagnostics"])
        self.assertEqual(report["state"], "verified")
        self.assertEqual(report["diagnostics"], [])
        digest = sha256(source.encode()).hexdigest()
        resolution = report["resolution"]
        self.assertIs(resolution["complete"], True)
        for item in (report, resolution["mir"], report["baseline"]):
            self.assertEqual((item["unit"], item["revision"]), (unit, digest))

        emission = report["emission"]
        names = [row["name"] for row in expected["declarations"]]
        self.assertEqual(emission["names"], names)
        mapped = [n for n in resolution["mir"]["nodes"]
                  if n["kind"] in ("declaration", "step", "branch", "reason")]
        origins = emission["origins"]
        self.assertEqual([r["id"] for r in origins], [n["id"] for n in mapped])
        for row in origins:
            for key, data in (("source", source.encode()), ("generated", emission["code"].encode())):
                start, end = row[key]
                self.assertTrue(0 <= start < end <= len(data))
                self.assertTrue(data[start:end].decode().strip())

        audit = report["audit"]
        self.assertIs(audit["audited"], True)
        self.assertIs(audit["comparison"]["corresponds"], True)
        self.assertEqual(audit["policy"], dict(foundation=sorted(ALLOWED), additional=[]))
        previous = 0
        for stage, exchange in (
            ("baseline", report["baseline"]["original"]),
            ("resolved", report["baseline"]["resolved"]),
            ("first", report["first"]), ("second", report["second"]),
        ):
            request, result = exchange["request"], exchange["result"]
            self.assertEqual((request["version"], request["method"]), (2, "verify"))
            self.assertGreater(request["id"], previous)
            previous = request["id"]
            self.assertEqual(request["params"]["closure"], 1)
            self.assertEqual(request["params"]["names"], names)
            self.assertEqual(result["status"], "accepted", result["diagnostics"])
            # The v2 reference validates closed scoped graphs. Audit the
            # optional transitive inventory separately before comparing Core.
            data = {k: v for k, v in result.items() if k != "closure"}
            self.assertTrue(checked_result(data, names, [], ALLOWED) is data, stage)
            check_inventory(self, result, audit["inventories"][stage])
            if stage in ("first", "second"):
                self.assertEqual(request["params"]["code"], emission["code"])
                self.compare_result(expected, result)
            else:
                for before, target in zip(expected["declarations"], result["declarations"], strict=True):
                    self.assertEqual(target["kind"], before["kind"])
                    if before["kind"] == "def":
                        compare_declaration(self, before, target)
                    else:
                        self.check_claim(before, target)
        first, second = (report[key]["result"] for key in ("first", "second"))
        self.assertTrue({k: v for k, v in first.items() if k != "timingsNs"} ==
                        {k: v for k, v in second.items() if k != "timingsNs"})
