"""Rebuild native Lath entry points without their upstream implementation files."""

from dataclasses import dataclass, replace
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from tests.formal_audit import (check_build, check_comparator, encode, printed_axioms,
                                proof_boundary, reconcile)
from tests.formal_proofs import (check_baseline, lean_env, observe)
from tests.formal_reference import (ROOT, command, file_hash, inspect, objects,
                                    output_directory, publish, workspace)
from tests.formal_scalars import PREVIEW, PROBE
from tools.formal_projects import (ANTHROPIC, AXIOMS, OPENAI, digest, environment,
                                   git, module_file, require)
from tools.specification import parse


@dataclass(frozen=True)
class Manuscript:
    file: str
    module: str
    imports: tuple[str, ...]
    claims: tuple[str, ...]
    helpers: tuple[str, ...] = ()

    def source(self):
        return (ROOT / "docs/milestones" / self.file).read_text(encoding="utf-8")

    def emit(self, source):
        """Keep generation untrusted and check identity before any Lean call."""
        process = subprocess.run([PREVIEW, "library-proof"], input=source.encode(),
                                 cwd=ROOT, capture_output=True, timeout=60)
        result = json.loads(process.stdout)
        require(process.returncode == 0 and result.get("state") == "pending"
                and result["verified"] is False and result["complete"] is True
                and result["diagnostics"] == [], f"Rejected manuscript {result.get('diagnostics')}")
        mir, out = result["mir"], result["emission"]
        require(mir["unit"] == out["module"] == self.module and
                mir["revision"] == digest(source.encode()) and mir["verified"] is False
                and mir["extensions"] == {"libraryProofs": 1}, "Changed source identity")
        require(tuple(out["names"]) == self.claims, "Changed target roster")
        require(tuple(out["imports"]) == self.imports, "Forbidden import")
        # Also check the actual header, independent of the emitter's import list.
        code = out["code"]
        imports = ["import «" + n.replace(".", "».«") + "»" for n in self.imports]
        require([line for line in code.splitlines() if line.lstrip().startswith("import ")] == imports
                and code.startswith("\n".join(imports) + "\nset_option autoImplicit false\n"),
                "Changed import header")
        require(not any(term in code for term in ("sorry", "admit", "#eval", "run_meta", "by Lean")),
                "Escaped proof")
        original = source.encode()
        origins = {n["id"]: n["span"] for n in mir["syntax"]}
        start = 0
        for record in out["mapping"]:
            lo, hi = record["lean"]
            require(lo == start and lo < hi and origins[record["origin"]] == record["span"],
                    "Missing source correspondence")
            a, b = record["span"]
            require(original[a:b].decode().strip(), "Empty source origin")
            start = hi
        require(start == len(code.encode()), "Unmapped generated content")
        return result


ISP = Manuscript("isp-hilbert-spaces/Solution.lath", ANTHROPIC.solution,
                 ("Statement", "Minimal.Main"), ANTHROPIC.targets)
DAUGAVET = Manuscript("Daugavet/Main.lath", OPENAI.solution,
                      ("OAI.Analysis.Daugavet.LimitingSlices",), OPENAI.targets[1:])


RENORMING = "OAI.ExactModuli.no_equivalent_auc"
EXACT = Manuscript("Daugavet/ExactModuli.lath", "OAI.Analysis.Daugavet.ExactModuli",
                   ("OAI.Analysis.Daugavet.EquivalentNorm",), (RENORMING, OPENAI.targets[0]),
                   (RENORMING,))


def manuscript_shape(source):
    """Independently read the ordered grammar, including step and branch forms."""
    [module] = parse(source).children
    require(module.kind == "libraryModule", "Missing library module")
    data = source.encode()
    ns = next(n for n in module.children if n.kind == "libraryNamespace")
    namespace = data[ns.start:ns.end].decode().strip()
    aliases, roles = {}, []

    def visit(node):
        if node.kind == "libraryClaim" and node.children[2].kind == "publishedName":
            actual = json.loads(node.children[2].children[1].text)
            full = actual if namespace == "_" else namespace + "." + actual
            require(full not in aliases, "Duplicate published name")
            aliases[full] = node.children[1].text
        if node.kind == "libraryUse":
            path = node.children[1].children[0]
            name = (json.loads(path.text) if path.kind == "TEXT" else
                    data[path.start:path.end].decode().strip())
            require(name not in aliases, "Duplicate external name")
            aliases[name] = node.children[3].text
            return None
        if node.kind == "NL":
            return None
        if node.kind in ("libraryBinder", "deductionStep"):
            first, second = node.children[:2]
            options = ("assume", "let") if node.kind == "libraryBinder" else ("take", "assume")
            if first.text in options and second.text != "_":
                roles.append(first.text)
        if node.kind == "proved":
            return ("proved",)
        value = "≤" if node.text == "<=" else node.text
        return node.kind, value, tuple(y for child in node.children if (y := visit(child)) is not None)

    shape = visit(module)
    return aliases, roles, digest(encode(shape))


def round_trip(source, emission):
    """Recover the manuscript from Lean, with names but no proof or source map."""
    aliases, roles, shape = manuscript_shape(source)
    code = emission["code"]
    aliases = {path: name for path, name in aliases.items()
               if path in emission["names"] or "_root_.«" + path.replace(".", "».«") + "»" in code}
    request = dict(code=code, module=emission["module"], aliases=aliases, roles=roles)
    reply = json.loads(subprocess.check_output([PREVIEW, "library-import"], input=encode(request),
                                               cwd=ROOT, timeout=60))
    require(reply["verified"] is False and reply["state"] == "pending"
            and reply["diagnostics"] == [] and reply["inputSHA256"] == digest(code.encode()),
            "Invalid reverse conversion")
    require(manuscript_shape(reply["source"]) == (aliases, roles, shape),
            "Changed manuscript structure")
    for key in ("module", "imports", "names", "code"):
        require(reply["emission"][key] == emission[key], f"Changed round-trip {key}")
    return dict(sourceSHA256=digest(reply["source"].encode()), structureSHA256=shape,
                emittedSHA256=reply["inputSHA256"], roles=roles)


def single_claim(source, name):
    """Isolate a written proof, retaining the complete header and no sibling proofs."""
    [module] = parse(source).children
    claims = [item for item in module.children if item.kind == "libraryClaim"]
    [target] = [item for item in claims if item.children[1].text == name]
    data = source.encode()
    return (data[:claims[0].start] + data[target.start:target.end]).decode()


def expected(project):
    root = ROOT / "docs/evidence"
    baseline = root / (project.task + "-reference.json")
    record = json.loads(baseline.read_text())
    proof = json.loads((root / (project.task + "-proofs.json")).read_text())
    check_baseline(project, record)
    require(proof["referenceSHA256"] == file_hash(baseline) and proof["upstream"] == project.revision
            and tuple(t["name"] for t in proof["terms"]) == project.targets, "Wrong proof baseline")
    return record, {t["name"]: t for t in proof["terms"]}


def emit_scalar(project):
    if project == OPENAI:
        source, ref, name = ("HalfEnvelope", "OAI.Analysis.Daugavet.UpperBounds",
                             "OAI.ExactModuli.half_envelope")
    else:
        source, ref, name = "SquareBound", "Minimal.Slots", "IspMinimal.le_of_sq_le"
    path = ROOT / "docs/milestones" / (source + ".lath")
    requests = [dict(source=path.read_text(), unit="Scalar", budget=64)]
    [result] = json.loads(subprocess.check_output([PROBE, "compile"], cwd=ROOT, timeout=60,
                                                  input=json.dumps(requests).encode()))
    require(result["state"] == "pending" and result["verified"] is False, "Missing scalar replay")
    emitted = result["emission"]
    code = emitted["code"]
    require(emitted["names"] == [name] and code.startswith("import Mathlib.Data.Real.Basic\n")
            and code.count("import ") == 1, "Unexpected scalar module")
    return path, ref, name, code


def scalar(env, project):
    """Repeat the native manuscript on this pin against the imported supporting lemma."""
    path, ref, name, code = emit_scalar(project)
    # Replay the exact 4.19 output. 4.34.1 renamed the module and
    # reports the two proof-binder names in the square lemma's ∀ type.
    warnings = (("Lean.deprecatedModuleExt",
                 "'Mathlib.Data.Real.Basic' has been deprecated: please replace this import by"),)
    if project == ANTHROPIC:
        warnings += tuple(("linter.unusedVariables",
                           f"Variable name `{binder}` is not explicitly referenced.")
                          for binder in ("hb", "h"))
    actual = observe(env, code, [name], project.import_roots, label="Scalar", warnings=warnings,
                     spine=project == ANTHROPIC)
    reference = observe(env, f"import {ref}\n", [name],
                        (project.solution, project.challenge), label="ScalarReference",
                        spine=project == ANTHROPIC)
    a, b = actual["terms"][0], reference["terms"][0]
    require(a["levelParams"] == b["levelParams"] and a["type"]["core"] == b["type"]["core"],
            "Changed scalar statement")
    if project == ANTHROPIC:
        # The published proof uses LE.le.trans. The Lath calculation
        # uses Trans.trans with instTransLE. Compare both checked arguments.
        app, ref = a["application"], b["application"]
        require(app["head"] == "Trans.trans" and ref["head"] == "LE.le.trans"
                and app["prefix"] == ref["prefix"] and len(app["prefix"]) == 4
                and app["arguments"] == ref["arguments"] and len(app["arguments"]) == 2,
                "Changed square proof operands")
        uses = {r["name"] for r in a["binders"] if r["directUses"]}
        require({"hb", "h"} <= uses, "Missing sign or square evidence")
    print(" ", name, "matched", a["type"]["core"], flush=True)
    return {"manuscript": file_hash(path), "emitted": digest(code.encode()),
            "actual": actual, "reference": reference}


def check_term(value, baseline):
    require(value["levelParams"] == baseline["levelParams"]
            and value["type"]["core"] == baseline["type"]["core"], "Changed statement")
    require(value["body"]["core"] == baseline["body"]["core"], "Changed proof")
    require(value["axioms"] == baseline["axioms"], "Changed proof axioms")


def lean_error(text, reason):
    # Lean emits both plain kernel errors and classified elaborator errors.
    # A filename, location and error header are required in either case.
    diagnostics = re.split(r"(?m)^Wrong\.lean:\d+:\d+: ", text)[1:]
    return any(re.match(r"error(?:\(lean\.[\w.]+\))?: ", entry) and reason in entry
               for entry in diagnostics)


def wrong_step(env, code, reason):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Wrong.lean"
        path.write_text(code, encoding="utf-8")
        proc = subprocess.run(["lean", path.name], cwd=tmp, capture_output=True, timeout=300, env=env)
        text = (proc.stdout + proc.stderr).decode()
        require(proc.returncode == 1 and lean_error(text, reason),
                f"Unexpected mutation outcome {proc.returncode} {text[:500]}")
        return {"code": digest(code.encode()), "exit": proc.returncode, "error": text.strip()}


def supporting_terms(project, baseline, owners, graph):
    """The reference archive is independent of the replacement proofs."""
    directory = ROOT / "docs/evidence"
    path = directory / (project.task + "-support.json")
    ref = json.loads(path.read_text())
    [audit] = [c for c in baseline["commands"] if c["argv"][-1] == "LathAudit.lean"]
    require(ref["referenceSHA256"] == file_hash(directory / (project.task + "-reference.json"))
            and ref["graphSHA256"] == audit["recordsSHA256"]
            and ref["upstream"] == project.revision, "Wrong helper reference")
    require(ref["owners"] == owners and tuple(t["name"] for t in ref["terms"]) == tuple(owners),
            "Changed supporting inventory")
    for name, owner in owners.items():
        require(graph[name]["module"] == owner, f"Moved supporting theorem {name}")
    return {t["name"]: t for t in ref["terms"]}, ref["boundary"]


def expected_helpers(project, baseline, owners, graph):
    terms, expected = supporting_terms(project, baseline, owners, graph)
    boundary = proof_boundary(graph, project.targets, tuple(owners))
    require(boundary == expected, "Changed dependency outside supporting proofs")
    return terms, boundary


def verify_terms(port, baseline, terms, project_report, observations, *, helpers, boundary):
    checked = {c["name"]: c for c in baseline["audit"]["targets"]}
    actual = {c["name"]: c for c in project_report["targets"]}
    for value in observations["terms"]:
        name = value["name"]
        if name in port.helpers:
            expected = helpers[name]
            for field in ("levelParams", "type", "axioms"):
                require(value[field] == expected[field], f"Changed supporting {field} for {name}")
            print(" ", name, "checked supporting statement", value["type"]["core"], flush=True)
            continue
        check_term(value, terms[name])
        require(actual[name]["module"] == checked[name]["module"] == port.module,
                f"Wrong declaration site {name}")
        fields = ["typeDependencies", "proofDependencies"]
        if not boundary or not boundary[name]["helpers"]:
            fields.append("transitiveSHA256")
        for field in fields:
            require(actual[name][field] == checked[name][field], f"Changed {field} for {name}")
        require(actual[name]["solution"]["core"] == value["type"]["core"],
                "Imported declaration changed")
        print(" ", name, "checked body", value["body"]["core"], flush=True)


class Candidate(unittest.TestCase):
    """A separate root per suite, retained just for that suite's checks."""

    output_suffix = ""

    @classmethod
    def check_workspace(cls, generated, rendered):
        """Full rebuilds check the staged files before Lake creates any outputs."""

    @classmethod
    def stage_supplements(cls, generated, rendered):
        """Additional native modules, if any, belong in the same clean build."""

    def checked_helpers(self, owners, graph):
        return expected_helpers(self.project, self.baseline, owners, graph)

    @classmethod
    def setUpClass(cls):
        cls.root = Path(os.environ["LATH_FORMAL_MATH_ROOT"]).resolve(strict=True)
        project = cls.project
        cls.baseline, cls.original = expected(project)
        cls.env = environment(cls.root, project)
        files = project.inputs(cls.root)
        cls.files = files
        cls.packages, cls.pins = project.packages(cls.root, files, cls.env)
        require(cls.pins == cls.baseline["packages"], "Foreign packages")
        cls.output = output_directory(cls.task + cls.output_suffix)
        cls.sources = {}
        generated, rendered = {}, {}
        for port in cls.ports:
            source = port.source()
            if len(port.claims) == 1:
                source = single_claim(source, port.claims[0].rsplit(".", 1)[1])
            cls.sources[port.module] = source
            r = port.emit(source)
            out = r["emission"]
            code = out["code"].encode()
            name = module_file(port.module)
            require(name in files and files[name] != code, "Missing replacement")
            generated[name] = code
            rendered[port.module] = {
                "path": port.file, "source": digest(source.encode()), "original": digest(files[name]),
                "roundTrip": round_trip(source, out),
                "emission": digest(code), "mir": digest(encode(r["mir"])), "imports": out["imports"],
                "targets": out["names"], "steps": [n["form"] for n in r["mir"]["nodes"]
                                                  if n["kind"] == "step"],
                "library": [n["external"] for n in r["mir"]["nodes"] if n["kind"] == "library"],
            }
        cls.stage_supplements(generated, rendered)
        # Replace the source bytes in memory before the first file is created.
        # Never materialize a replaced original or copy its build directory.
        ctx = workspace({**files, **generated}, cls.packages)
        cls.path = ctx.__enter__()
        cls.addClassCleanup(ctx.__exit__, None, None, None)
        cls.check_workspace(generated, rendered)
        cls.log = []
        built = check_build(project, command(cls.path, cls.env, project.build, cls.log, cls.output))
        cls.artifacts = objects(cls.path, project.import_roots)
        cls.lean = lean_env(cls.path, cls.env)
        cls.record = dict(
            version=1, task=cls.task, lath=git(ROOT, "rev-parse", "HEAD").decode().strip(),
            upstream=project.revision, lock=project.manifest, allowedAxioms=AXIOMS,
            reference=file_hash(ROOT / "docs/evidence" / (project.task + "-reference.json")),
            baseline=file_hash(ROOT / "docs/evidence" / (project.task + "-proofs.json")),
            built=built, objects=cls.artifacts, generated=rendered, commands=cls.log,
            retained=[m for m in project.modules if m not in rendered],
        )

    @classmethod
    def tearDownClass(cls):
        require(cls.project.inputs(cls.root) == cls.files, "Upstream input changed")
        require(cls.project.packages(cls.root, cls.files, cls.env) == (cls.packages, cls.pins),
                "Project packages changed")
        require(objects(cls.path, cls.project.import_roots) == cls.artifacts, "Changed build outputs")
        require(environment(cls.root, cls.project) == cls.env, "Changed verification tools")
        publish(cls.record, cls.output)

    def check_imports(self):
        for port in self.ports:
            source = self.sources[port.module]
            for forbidden in (port.module, self.project.challenge):
                changed = source.replace("import ", f"import {forbidden}\nimport ", 1)
                with self.assertRaisesRegex(ValueError, "Forbidden import|module.import"):
                    port.emit(changed)
            for escape in ("by Lean exact h", "by sorry", "by admit"):
                with self.assertRaisesRegex(ValueError, "syntax.invalid"):
                    port.emit(source.replace("proof\n", f"proof\n  {escape}\n", 1))

    def check_replacement(self, *, comparator):
        claims = tuple(name for port in self.ports for name in port.claims)
        owners = {name: port.module for port in self.ports for name in port.helpers}
        require(len(set(claims)) == len(claims), "Duplicate target")
        require(all(set(port.helpers) <= set(port.claims) for port in self.ports)
                and owners.keys().isdisjoint(self.project.targets), "Invalid supporting claims")
        targets = tuple(n for n in claims if n not in owners)
        require(set(targets) <= set(self.project.targets), "Unsupported entry point")
        selected = replace(self.project, targets=targets)
        if comparator:
            require(targets == self.project.targets, "Comparator requires the full inventory")
        script = self.path / "scripts/PrintAxioms.lean"
        if not comparator or not script.exists():
            script = self.path / "LathAxioms.lean"
            script.write_text(f"import {self.project.solution}\n" + "".join(
                f"#print axioms {n}\n" for n in targets), encoding="utf-8")
        cmd = ["lake", "env", "lean", str(script.relative_to(self.path))]
        printed = printed_axioms(selected, command(self.path, self.env, cmd, self.log, self.output))
        self.log[-1]["sourceSHA256"] = file_hash(script)
        solution = inspect(selected, self.path, self.env, self.log, False, self.output)
        challenge = inspect(selected, self.path, self.env, self.log, True, self.output)
        audit = reconcile(selected, solution, challenge, printed)
        self.record["audit"] = audit
        helpers, boundary = {}, {}
        if owners:
            helpers, boundary = self.checked_helpers(owners, solution[2])
            self.record.update(boundary=boundary, originalHelpers=helpers)
        for port in self.ports:
            body = observe(self.lean, f"import {port.module}\n", port.claims,
                           (self.project.challenge,))
            verify_terms(port, self.baseline, self.original, audit, body,
                         helpers=helpers, boundary=boundary)
            self.record["generated"][port.module]["evidence"] = body
        if comparator:
            cmd = ["lake", "env", "comparator", self.project.config]
            text = command(self.path, self.env, cmd, self.log, self.output)
            comparison = check_comparator(self.project, text)
            self.record["comparator"] = comparison
            for verdict in comparison["verdicts"]:
                print(" ", verdict, flush=True)

    def reject_step(self, port, before, after, reason):
        source = self.sources[port.module]
        self.assertEqual(source.count(before), 1)
        mutation = source.replace(before, after)
        code = port.emit(mutation)["emission"]["code"]
        outcome = wrong_step(self.lean, code, reason)
        self.record.setdefault("mutations", []).append(
            dict(before=before, after=after, source=digest(mutation.encode()), **outcome))
        print("  rejected", after, reason, flush=True)
        return outcome["error"]

    def reject_valid_change(self, port, before, after, target, reason):
        source = self.sources[port.module]
        self.assertEqual(source.count(before), 1)
        mutation = source.replace(before, after)
        code = port.emit(mutation)["emission"]["code"]
        altered = observe(self.lean, code, [target], (self.project.challenge, port.module),
                          label="Altered")
        [term] = altered["terms"]
        with self.assertRaisesRegex(ValueError, reason):
            check_term(term, self.original[target])
        self.record.setdefault("mutations", []).append(
            dict(before=before, after=after, source=digest(mutation.encode()), exit=0,
                 rejected=reason, type=term["type"], body=term["body"]))
        print("  Lean accepted", after, "comparison rejected", reason, flush=True)
