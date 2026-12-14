"""P03. Match the locked paper against a separately written Lean manuscript."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tests.qualification_modules import snapshot, unique
from tests.qualification_packages import (
    FOUNDATION, ROOT, canonical, digest, hash_file, identity, manifest,
)

PROBE = ROOT / "target/release/examples/project_conversion_probe"
FIXTURES = ROOT / "crates/lath/examples/project_conversion"
REFERENCE = (FIXTURES / "Expected.lean").read_bytes().decode()
PATHS = ("vendor/Number/Seed.lath", "vendor/Scale/Base.lath", "Notes/Tools.lath", "Conclusion.lath")
ORDER = ("Number.Base", "Scale.Base", "Study.Draft", "Study.Conclusion")
IMPORTS = ((), (), (1, 0), (0, 2))
# A path, module, local name and ordinal identify different things. These
# tables are written from the examples, without running a production linker.
# The final column contains *direct* uses in either the claim or its evidence.
DECLARATIONS = (
    (0, "hidden", "definition", "private", False, ()),
    (0, "step", "definition", "public", False, ()),
    (0, "value", "definition", "public", True, (0, 1)),
    (0, "next", "definition", "public", True, (2,)),
    (0, "inner", "lemma", "private", False, (2,)),
    (0, "fixed", "theorem", "public", True, (2, 4)),
    (0, "twin", "lemma", "public", True, (2,)),
    (1, "value", "definition", "public", True, ()),
    (1, "increasing", "theorem", "public", True, ()),
    (2, "both", "definition", "public", True, (2, 7)),
    (2, "selected", "theorem", "public", True, (2, 5)),
    (3, "conclusion", "theorem", "public", True, (2, 10)),
    (3, "reverse", "theorem", "public", True, ()),
)
NAMES = [f"{ORDER[m]}.{local}" for m, local, *_ in DECLARATIONS]
ALIASES = [f"LathProject{i}" for i in range(len(NAMES))]
PROJECT = dict(zip(ALIASES, NAMES, strict=True))
REFERENCES = (
    (0, 1, 2, 2, 2, 2, 2, 4, 2, 2),
    (),
    (2, 2, 7, 2, 2, 5, 9),
    (10, 2, 2, 10, 11),
)
PREFIX = "project_conversion."
EDGES = {
    "app": ("function", "argument"), "lambda": ("domain", "body"),
    "forall": ("domain", "body"), "let": ("type", "value", "body"),
    "proj": ("structure",), "const": (), "sort": (), "bvar": (), "nat": (), "string": (),
}


def inputs(expand=False):
    files = {
        "lath.toml": manifest("Study", Scale="vendor/Scale", Number="vendor/Number"),
        "vendor/Scale/lath.toml": manifest("Scale"),
        "vendor/Number/lath.toml": manifest("Number"),
    }
    for path in PATHS:
        text = (FIXTURES / Path(path).name).read_bytes().decode()
        files[path] = text.replace("\n", "\r\n") if path == PATHS[2] else text
    if expand:
        files[PATHS[0]] = files[PATHS[0]].replace("by Lean rfl", "by reflexivity")
    return files


def reflexive_term(expand):
    """Core for @rfl Nat value or @rfl Nat (0 + 1), specified independently."""
    def const(name, *levels):
        return digest(canonical([False, dict(kind="const", name=name, levels=list(levels))]))

    def application(function, argument, binder="implicit"):
        node = dict(kind="app", binderInfo="Lean.BinderInfo." + binder,
                    function=function, argument=argument)
        return digest(canonical([binder == "instImplicit", node]))

    nat = const("Nat")

    def numeral(value):
        literal = digest(canonical([False, dict(kind="nat", value=str(value))]))
        of_nat = application(application(const("OfNat.ofNat", "zero"), nat), literal, "default")
        instance = application(const("instOfNatNat"), literal, "default")
        return application(of_nat, instance, "instImplicit")

    term = const("LathProject2")
    if expand:
        add = const("HAdd.hAdd", "zero", "zero", "zero")
        for _ in range(3):
            add = application(add, nat)
        instance = application(application(const("instHAdd", "zero"), nat),
                               const("instAddNat"), "instImplicit")
        plus = application(add, instance, "instImplicit")
        term = application(application(plus, numeral(0), "default"), numeral(1), "default")
    rfl = application(const("rfl", {"succ": "zero"}), nat)
    return application(rfl, term)


def direct(i):
    return sorted(NAMES[j] for j in DECLARATIONS[i][-1])


def closure(i):
    reached = set()
    todo = list(DECLARATIONS[i][-1])
    while todo:
        j = todo.pop()
        if j not in reached:
            reached.add(j)
            todo.extend(DECLARATIONS[j][-1])
    return sorted(NAMES[j] for j in reached)


def rows_by_file(m):
    return [i for i, row in enumerate(DECLARATIONS) if row[0] == m]


class ProjectConversionTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(TemporaryDirectory()))
        self.probes = []

    def invoke(self, root, operation, *, error=None, **options):
        before = snapshot(self.base)
        data = canonical(dict(root=str(root), operation=operation, **options))
        with subprocess.Popen([PROBE], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            if operation == "roundtrip":
                self.probes.append(child.pid)
            try:
                stdout, stderr = child.communicate(data, timeout=900)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
                raise
            self.assertEqual(child.returncode, 0, stderr[:1000])
        self.assertEqual(stderr, b"")
        if operation != "lock":
            self.assertEqual(snapshot(self.base), before)
        response = json.loads(stdout, object_pairs_hook=unique)
        if error:
            self.reject(response, error)
        elif isinstance(response, dict):
            self.assertNotIn("error", response, response.get("error"))
        return response

    def reject(self, response, error):
        self.assertEqual(set(response), {"error"})
        self.assertEqual(response["error"]["message"].partition(":")[0], error,
                         response["error"]["message"][:500])
        self.assertIs(type(response["error"]["offset"]), int)

    def prepare(self, label, reversed_order=False, *, expand=False):
        root = self.base / label
        files = inputs(expand)
        for path in sorted(files, reverse=reversed_order):
            target = root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(files[path].encode())
        linked = self.invoke(root, "lock")
        for path, original in files.items():
            self.assertEqual((root / path).read_bytes(), original.encode())
        self.assertIs(linked["verified"], False)
        self.assertIs(linked["complete"], True)
        self.assertEqual(linked["proofState"], "unchecked")
        self.assertEqual(linked["order"], list(ORDER))
        self.assertEqual(linked["lock"]["root"], identity(root))
        self.assertEqual(linked["lock"]["packages"], [
            dict(identity(root / path), files={name: hash_file(root / path / name)}, paths=[path])
            for path, name in (("vendor/Number", "Seed.lath"), ("vendor/Scale", "Base.lath"))
        ])
        env = linked["lock"]["environment"]
        self.assertEqual(env["compiler"]["sha256"], hash_file(PROBE))
        self.assertEqual(env["policy"], dict(foundation=FOUNDATION, additional=[], trustLevel=0))
        self.assertEqual((root / "lath.lock").read_bytes(), canonical(linked["lock"]) + b"\n")
        self.assertEqual(linked["lockSha256"], hash_file(root / "lath.lock"))
        self.assertEqual(linked["snapshot"], digest(canonical({
            k: v for k, v in linked.items() if k != "snapshot"
        })))
        self.graph(linked["modules"], files)
        return root, linked

    def graph(self, modules, files):
        self.assertEqual([row["name"] for row in modules], list(ORDER))
        for m, module in enumerate(modules):
            path = PATHS[m]
            source = files[path].encode()
            self.assertEqual(module["path"], path)
            self.assertEqual(module["revision"], digest(source))
            self.assertEqual(module["imports"], [ORDER[i] for i in IMPORTS[m]])
            ids = rows_by_file(m)
            self.assertEqual(module["exports"], [NAMES[i] for i in ids if DECLARATIONS[i][4]])
            self.assertEqual([d["id"] for d in module["declarations"]], [NAMES[i] for i in ids])
            for i, decl in zip(ids, module["declarations"], strict=True):
                _, name, form, visibility, exported, _ = DECLARATIONS[i]
                self.assertEqual((decl["name"], decl["form"], decl["visibility"]),
                                 (name, form, visibility))
                self.assertIs(decl["exported"], exported)
                self.assertEqual(decl["dependencies"], direct(i))
                self.assertEqual(decl["closure"], closure(i))
                self.assertTrue(decl["signature"])
            self.assertEqual([ref["target"] for ref in module["references"]],
                             [NAMES[i] for i in REFERENCES[m]])
            last = 0
            for ref in module["references"]:
                start, end = ref["span"]
                self.assertTrue(last <= start < end <= len(source))
                self.assertEqual(ref["name"], source[start:end].decode())
                self.assertTrue(ref["target"].endswith("." + ref["name"])
                                or ref["target"] == ref["name"])
                last = end

    def term(self, row, key):
        # Substitute already checked children in each node. Compare structural
        # digests, independent of DAG sharing and binder display names. Keep
        # instance roles, binder kinds, universe arguments and variable indices.
        expression = row[key]
        terms = []
        scopes = []
        used = set()
        slots = row["instances"][key]
        self.assertEqual(slots, sorted(set(slots)))
        for i, raw in enumerate(expression["nodes"]):
            node = raw.copy()
            kind = node["kind"]
            if kind in {"let", "lambda", "forall"}:
                del node["name"]
            free = node["index"] + 1 if kind == "bvar" else 0
            for field in EDGES[kind]:
                child = node[field]
                self.assertTrue(type(child) is int and 0 <= child < i)
                used.add(child)
                free = max(free, scopes[child] - int(field == "body"))
                node[field] = terms[child]
            terms.append(digest(canonical([i in slots, node])))
            scopes.append(free)
        self.assertEqual(expression["root"], len(terms) - 1)
        self.assertEqual(used, set(range(len(terms) - 1)))
        self.assertTrue(set(slots) <= set(range(len(terms))))
        self.assertEqual(scopes[-1], 0)
        return terms[-1]

    def endpoint(self, exchange):
        """Recompute constants, scoped terms, dependencies and each reachable axiom."""
        request, result = exchange["request"], exchange["result"]
        self.assertEqual(request["version"], 2)
        self.assertEqual(request["method"], "verify")
        self.assertEqual(request["params"]["closure"], 1)
        self.assertEqual(request["params"]["names"], ALIASES)
        self.assertEqual(result["status"], "accepted")
        rows = result["declarations"]
        self.assertEqual([r["name"] for r in rows], ALIASES)
        self.assertEqual([r["kind"] for r in rows],
                         ["def" if d[2] == "definition" else "theorem" for d in DECLARATIONS])
        self.assertEqual(result["unapproved"], dict.fromkeys(ALIASES, []))
        aux = result["auxiliaryEvidence"]
        self.assertEqual(result["auxiliaries"], [r["name"] for r in aux])
        graph = {row["name"]: row for row in result["closure"]}
        self.assertEqual([r["name"] for r in result["closure"]], sorted(graph))
        self.assertNotIn("sorryAx", graph)
        all_reached = set()
        signatures = []
        inventories = {}
        for row in rows + aux:
            name = row["name"]
            constants = {
                n["name"] for key in ("typeExpr", "bodyExpr") for n in row[key]["nodes"]
                if n["kind"] in ("const", "proj")
            }
            self.assertEqual(row["dependencies"], sorted(constants))
            self.assertEqual(graph[name], dict(name=name, kind=row["kind"],
                                               dependencies=sorted(constants)))
            todo = [name]
            reached = set()
            while todo:
                k = todo.pop()
                if k not in reached:
                    reached.add(k)
                    todo.extend(graph[k]["dependencies"])
            all_reached.update(reached)
            reached.remove(name)
            axes = sorted(k for k in reached if graph[k]["kind"] == "axiom")
            self.assertTrue(set(axes).issubset(FOUNDATION))
            self.assertEqual(row["axioms"], axes)
            inventories[name] = dict(dependencies=sorted(reached), axioms=axes)
            if name in PROJECT:
                i = ALIASES.index(name)
                self.assertEqual(sorted(PROJECT[n] for n in constants if n in PROJECT), direct(i))
                self.assertEqual(sorted(PROJECT[n] for n in reached if n in PROJECT), closure(i))
            else:
                self.assertIn(row["owner"], ALIASES)
                self.assertIn(name, graph[row["owner"]]["dependencies"])
            signatures.append((name, row["kind"], row.get("owner"), row["levelParams"],
                               row["imports"], self.term(row, "typeExpr"),
                               self.term(row, "bodyExpr"), axes))
        self.assertEqual(all_reached, set(graph))
        self.assertEqual(result["axioms"], {a: inventories[a]["axioms"] for a in ALIASES})
        self.assertEqual(result["axioms"], {
            name: FOUNDATION if i == 8 else [] for i, name in enumerate(ALIASES)
        })
        self.assertTrue(any(r["instances"]["bodyExpr"] for r in rows))
        return (digest(canonical(result["closure"])), signatures), inventories

    def verify_lath(self, evidence, reference):
        self.assertIs(evidence["verified"], True)
        self.assertEqual(evidence["state"], "verified")
        self.assertIs(evidence["audit"]["audited"], True)
        self.assertIs(evidence["audit"]["comparison"]["corresponds"], True)
        self.assertEqual(evidence["audit"]["policy"]["additional"], [])
        self.assertEqual(evidence["completion"]["evidence"], "checked")
        self.assertEqual([d["name"] for d in evidence["completion"]["declarations"]], ALIASES)
        for key in ("original", "resolved"):
            exchange = evidence["baseline"][key]
            self.assertEqual(exchange["result"]["status"], "accepted")
            self.assertEqual(exchange["request"]["params"]["closure"], 1)
            self.assertEqual(exchange["request"]["params"]["names"], ALIASES)
        for key in ("first", "second"):
            exchange = evidence[key]
            observed, inventories = self.endpoint(exchange)
            self.assertEqual(observed, reference)
            self.assertEqual(evidence["audit"]["inventories"][key], inventories)
            self.assertEqual(exchange["request"]["params"]["code"], evidence["emission"]["code"])
        ids = [evidence["baseline"][k]["request"]["id"] for k in ("original", "resolved")]
        ids.extend(evidence[k]["request"]["id"] for k in ("first", "second"))
        self.assertEqual(ids, sorted(set(ids)))

    def checked(self, report, linked, reference, *, exported, expand=False):
        self.assertEqual(report["status"], "converted")
        self.assertIs(report["verified"], True)
        self.assertEqual(report["version"], 1)
        self.assertIs(report["converted"], True)
        bundle = report["bundle"]
        self.assertEqual((bundle["format"], bundle["version"]), ("lath.project", 1))
        for key in ("snapshot", "lockSha256"):
            self.assertEqual(bundle[key], linked[key])
        self.assertEqual(set(report["files"]), set(PATHS))
        self.graph(report["modules"], report["files"])
        source = inputs(expand)
        expected_gaps = [
            [source[PATHS[0]].split("private define hidden")[0], "", "", "", "\n", "\n", "\n", ""],
            ["", "", ""],
            [source[PATHS[2]].split("define both")[0], "", "reference both\r\n"],
            [source[PATHS[3]].split("theorem conclusion")[0], "\n", "reference conclusion\n"],
        ]
        plain = deepcopy(bundle["modules"])
        for m, module in enumerate(plain):
            path = PATHS[m]
            gaps = module.pop("paper")
            self.assertEqual(len(gaps), len(rows_by_file(m)) + 1)
            self.assertEqual(gaps, expected_gaps[m])
            for manuscript in (source[path], report["files"][path]):
                self.assertTrue(manuscript.startswith(gaps[0]))
                self.assertTrue(manuscript.endswith(gaps[-1]))
                position = 0
                for gap in gaps:
                    position = manuscript.index(gap, position) + len(gap)
            for slot, row in enumerate(module["declarations"]):
                self.assertEqual(row.pop("alias"), ALIASES[rows_by_file(m)[slot]])
        self.assertEqual(plain, linked["modules"])
        self.assertIn("title \"Two increments\"\r\n", report["files"][PATHS[2]])
        self.assertIn("-- The name «value» alone would be ambiguous.\r\n", report["files"][PATHS[2]])
        self.assertNotIn("LathProject", "".join(report["files"].values()))
        baseline = report["conversion"]["import" if exported else "original"]["evidence"]
        self.assertEqual([row["id"] for row in report["inventory"]], NAMES)
        for i, entry in enumerate(report["inventory"]):
            self.assertEqual(entry["alias"], ALIASES[i])
            self.assertEqual(entry["dependencies"], direct(i))
            self.assertEqual(entry["closure"], closure(i))
            self.assertEqual(entry["axioms"], reference[1][i][-1])
            self.assertEqual(entry["instances"], baseline["result"]["declarations"][i]["instances"])
        if exported:
            self.assertIsNone(report["comparison"])
            self.assertEqual(report["projection"], report["conversion"]["lath"])
            self.verify_lath(report["conversion"]["original"], reference)
        else:
            self.assertEqual(report["projection"], report["comparison"]["lath"])
        for key in (("conversion", "restored") if exported else
                    ("conversion", "comparison", "restored")):
            stage = report[key]
            self.assertEqual(stage["status"], "converted")
            self.assertIs(stage["verified"], True)
            self.assertIs(stage["converted"], True)
            self.assertEqual(stage["fidelity"]["proofStructure"], "checked")
            self.assertIn(stage["class"], ("structured", "natural"))
            imported = stage["import"] if stage["language"] == "lath" else stage["original"]
            self.assertEqual(imported["status"], "imported")
            self.assertEqual(imported["source"], bundle["lean"])
            self.assertEqual(imported["revision"], digest(bundle["lean"].encode()))
            self.assertEqual(self.endpoint(imported["evidence"])[0], reference)
            self.verify_lath(stage["replay"], reference)

    def test_roundtrip(self):
        first = None
        for run in range(3):
            root, linked = self.prepare(f"clean-{run}/Paper", reversed_order=bool(run % 2))
            report = self.invoke(root, "roundtrip")
            original = report["reference"]
            self.assertEqual(original["status"], "imported", original["diagnostics"])
            self.assertEqual(original["source"], REFERENCE)
            expected, _ = self.endpoint(original["evidence"])
            self.checked(report, linked, expected, exported=True)
            # Timestamps and protocol sequence numbers are not manuscript identity.
            stable = digest(canonical([expected, *[report[key] for key in (
                "projection", "bundle", "modules", "files", "inventory")]]))
            if first is None:
                first = stable
            self.assertEqual(stable, first)
            print("P03 clean", run + 1, linked["snapshot"], stable)
            del report
        self.assertEqual(len(set(self.probes)), 3)

    def expanded(self, report, linked):
        # Preserve the original, unexpanded reference. Only two proof operands
        # change. Their claims and every other proof must remain unchanged.
        reference = report["reference"]
        self.assertEqual(reference["source"], REFERENCE)
        evidence = reference["evidence"]
        unexpanded, _ = self.endpoint(evidence)
        arithmetic = {"HAdd.hAdd", "OfNat.ofNat", "instAddNat", "instHAdd", "instOfNatNat"}
        expected = list(unexpanded[1])
        graph = deepcopy(evidence["result"]["closure"])
        by_name = {row["name"]: row for row in graph}
        for i in (4, 6):
            name = ALIASES[i]
            self.assertEqual(expected[i][6], reflexive_term(False))
            expected[i] = (*expected[i][:6], reflexive_term(True), expected[i][7])
            deps = set(by_name[name]["dependencies"])
            self.assertFalse(deps & arithmetic)
            by_name[name]["dependencies"] = sorted(deps | arithmetic)
        modified = (digest(canonical(graph)), expected)
        self.assertNotEqual(modified[0], unexpanded[0])
        self.checked(report, linked, modified, exported=True, expand=True)
        self.assertEqual(report["conversion"]["class"], "natural")

    def test_expansion(self):
        root, linked = self.prepare("expanded", expand=True)
        report = self.invoke(root, "roundtrip")
        self.expanded(report, linked)
        same_type = dict(report["bundle"], lean=REFERENCE)
        del report
        rejection = self.invoke(root, "compare", bundle=same_type, error=PREFIX + "mismatch")
        message = rejection["error"]["message"]
        self.assertIn("bodyExpr", message)
        self.assertIn("LathProject4", message)
        print("P03 expanded checked, unexpanded proof rejected at LathProject4.bodyExpr")

    def corruptions(self, bundle):
        # A correctly checked program does not authenticate a proposed manifest.
        for name, path, replacement in (
            ("version", ("version",), 2),
            ("format", ("format",), "other"),
            ("snapshot", ("snapshot",), "0" * 64),
            ("lock", ("lockSha256",), "f" * 64),
            ("module", ("modules", 0, "name"), "Study.Base"),
            ("paths", ("modules", 1, "path"), PATHS[0]),
            ("revision", ("modules", 1, "revision"), "0" * 64),
            ("imports", ("modules", 2, "imports"), [ORDER[0]]),
            ("gap", ("modules", 2, "paper", 0), "title \"A different paper\"\n"),
            ("reference", ("modules", 2, "references", 0, "target"), NAMES[7]),
            ("exports", ("modules", 0, "exports"), [NAMES[0]]),
            ("authority", ("verified",), True),
            ("lean_type", ("lean",), True),
            ("cached_evidence", ("evidence",), {"status": "accepted", "axioms": {}}),
        ):
            changed = deepcopy(bundle)
            target = changed
            for key in path[:-1]:
                target = target[key]
            self.assertNotEqual(target.get(path[-1]) if isinstance(target, dict)
                                else target[path[-1]], replacement)
            target[path[-1]] = replacement
            yield name, changed
        for key in ("snapshot", "lockSha256", "modules", "lean"):
            changed = deepcopy(bundle)
            del changed[key]
            yield "absent_" + key, changed
        for slot, field, value in (
            (0, "visibility", "public"), (1, "exported", True), (2, "name", "other"),
            (2, "id", NAMES[7]), (5, "form", "lemma"), (3, "type", "ℕ"),
            (3, "alias", ALIASES[2]), (5, "dependencies", [NAMES[2], NAMES[6]]),
            (5, "closure", []), (5, "signature", "fixed\n  show ⊥\n"),
        ):
            changed = deepcopy(bundle)
            declaration = changed["modules"][0]["declarations"][slot]
            self.assertNotEqual(declaration[field], value)
            declaration[field] = value
            yield field, changed
        for target, path in (("file", ("modules",)), ("declaration", ("modules", 0, "declarations"))):
            for action in ("remove", "insert", "reorder"):
                changed = deepcopy(bundle)
                rows = changed
                for key in path:
                    rows = rows[key]
                if action == "remove":
                    rows.pop()
                elif action == "insert":
                    rows.append(deepcopy(rows[-1]))
                else:
                    rows[0], rows[1] = rows[1], rows[0]
                yield action + "_" + target, changed

    def alternatives(self):
        # All mismatch cases below are valid proofs in their own right.
        lines = REFERENCE.splitlines(keepends=True)
        yield "order", "mismatch", "".join([lines[0], lines[2], lines[1], *lines[3:]])
        yield "omission", "mismatch", "".join(lines[:-1])
        yield "addition", "mismatch", REFERENCE + "theorem extra (n : ℕ) : n = n := rfl\n"
        for name, old, new in (
            ("definition", "LathProject2 + LathProject7", "LathProject7 + LathProject2"),
            ("local_choice", "Eq.symm h", "Eq.symm k"),
            ("proof_dependency", ":= LathProject5\n", ":= LathProject6\n"),
            ("equivalent_claim", "m = n := Eq.symm h", "n = m := h"),
            ("assumption", "(h k : n = m)", "(h : n = m) (k : n ≤ m)"),
            ("new_name", "LathProject12", "OtherName"),
            ("different_proof", "lt_add_one x", "lt_add_of_pos_right x zero_lt_one"),
            ("instances", "(x : ℝ)", "(x : ℕ)"),
        ):
            self.assertEqual(REFERENCE.count(old), 1)
            yield name, "mismatch", REFERENCE.replace(old, new)
        yield "invalid", "rejected", REFERENCE.replace("Eq.symm h", "h")
        yield "forbidden_command", "unsupported", REFERENCE + "#check Nat\n"
        yield "admission", "unsupported", REFERENCE.replace("Eq.symm h", "sorry")
        yield "axiom", "unsupported", REFERENCE + "axiom falseClaim : False\n"
        yield "untrusted_import", "unsupported", REFERENCE.replace("Mathlib.Data.Real.Basic", "Other")
        yield "empty", "unsupported", ""

    def test_tampering(self):
        root, linked = self.prepare("compare")
        original = self.invoke(root, "roundtrip")
        bundle = original["bundle"]
        expected, _ = self.endpoint(original["reference"]["evidence"])
        self.checked(original, linked, expected, exported=True)
        del original
        self.assertNotEqual(REFERENCE, bundle["lean"])
        proposed = dict(bundle, lean=REFERENCE)
        candidate = self.invoke(root, "compare", bundle=proposed)
        self.assertEqual(candidate["bundle"], proposed)
        self.checked(candidate, linked, expected, exported=False)
        del candidate
        cases = [(name, "metadata", value) for name, value in self.corruptions(bundle)]
        cases += [(name, error, dict(bundle, lean=text)) for name, error, text in self.alternatives()]
        self.assertEqual(len(cases), 51)
        self.assertEqual(len({name for name, _, _ in cases}), len(cases))
        results = self.invoke(root, "batch", bundles=[proposal for _, _, proposal in cases])
        self.assertEqual(len(results), len(cases))
        for result, (name, code, _) in zip(results, cases, strict=True):
            with self.subTest(case=name):
                self.reject(result, PREFIX + code)
                if code == "mismatch":
                    expected = {
                        "order": "name", "new_name": "name",
                        "omission": "declarations", "addition": "declarations",
                        "definition": "bodyExpr", "local_choice": "bodyExpr",
                        "proof_dependency": "bodyExpr", "different_proof": "bodyExpr",
                        "assumption": "typeExpr", "instances": "typeExpr",
                        "equivalent_claim": "typeExpr",
                    }
                    self.assertIn(expected[name], result["error"]["message"])
                print("P03 rejected", name, code)
        # Reuse the exact lock but change a root proof to its other valid premise.
        target = root / PATHS[-1]
        before = target.read_bytes()
        self.assertIn(b"by symmetry", before)
        target.write_bytes(before.replace(b"by symmetry", b"by Lean Eq.symm k"))
        self.invoke(root, "compare", bundle=bundle, error=PREFIX + "metadata")

    def test_rejections(self):
        root, _ = self.prepare("refusals")
        self.invoke(root, "cancel", error=PREFIX + "unavailable")
        self.invoke(root, "unbound", error=PREFIX + "unavailable")
        for count in (0, 65):
            self.invoke(root, "batch", bundles=[{}] * count, error=PREFIX + "limit")
        for path, name, code in (
            ("lath.lock", "absent_lock", "package.lock_mismatch"),
            ("lath.lock", "modified_lock", "package.lock_mismatch"),
            (PATHS[0], "import_changes", "package.lock_mismatch"),
        ):
            with self.subTest(name=name):
                target = root / path
                before = target.read_bytes()
                if name == "absent_lock":
                    target.unlink()
                elif name == "modified_lock":
                    target.write_bytes(before + b" ")
                else:
                    target.write_bytes(before.replace(b"hidden + step", b"step + hidden"))
                try:
                    self.invoke(root, "roundtrip", error=code)
                finally:
                    target.write_bytes(before)
                print("P03 rejected", name, code)
        target = root / PATHS[-1]
        text = target.read_text()
        for name, old, new, code in (
            ("private", "by Draft.selected", "by Number.Base.inner", "module.private"),
            ("unknown", "by Draft.selected", "by Draft.missing", "module.unbound"),
            ("missing_file", "import Draft", "import Missing", "module.missing"),
            ("hole", "by symmetry", "by ?missing", PREFIX + "incomplete"),
            ("false", "by symmetry", "by h", PREFIX + "rejected"),
            ("unapproved", "", "axiom denied\n  show ⊥\nend\n", PREFIX + "axiom"),
            ("open_claim", "", "conjecture openClaim\n  show ⊥\nend\n", PREFIX + "conjecture"),
            ("protected_definition", "", "define add_comm : ℕ = 1\n", "module.capture"),
            ("protected_private", "",
             "private lemma rfl\n  show 1 = (1 : ℕ)\nproof\n  by reflexivity\nend\n",
             "module.capture"),
            ("protected_binder", "",
             "lemma shadow\n  let le_refl : ℕ\n  show le_refl = le_refl\n"
             "proof\n  by reflexivity\nend\n", "module.capture"),
        ):
            with self.subTest(name=name):
                changed = text.replace(old, new) if old else text + new
                self.assertNotEqual(text, changed)
                target.write_bytes(changed.encode())
                self.invoke(root, "roundtrip", error=code)
                print("P03 rejected", name, code)

    def test_rust_controls(self):
        cases = ["project_replay_tests::" + name for name in (
            "checked_projection", "metadata_tampering", "ambiguous_aliases", "invalid_projects",
        )]
        result = subprocess.run([
            "cargo", "test", "--locked", "--offline", "--lib", "--", "--exact", *cases,
            "--test-threads=1",
        ], cwd=ROOT, text=True, capture_output=True, timeout=900)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertCountEqual(
            [line for line in result.stdout.splitlines() if line.startswith("test ") and " ... " in line],
            [f"test {name} ... ok" for name in cases],
        )
        self.assertIn(f"{len(cases)} passed; 0 failed; 0 ignored", result.stdout)
        for name in cases:
            print("P03", name)
