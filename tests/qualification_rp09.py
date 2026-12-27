"""RP09 • Check the interval entry point on the independent zeta23 pin."""

from contextlib import ExitStack
import json
import os
from pathlib import Path
import unittest

from tests.formal_audit import check_build, encode
from tests.formal_candidate import round_trip, wrong_step
from tests.formal_interval import (CUMULATIVE_TYPE, INTERVAL, INTERVAL_TYPE, check_statement,
                                   compare_interval)
from tests.formal_proofs import lean_env, observe
from tests.formal_reference import (ROOT, command, file_hash, fresh_sources, objects,
                                    output_directory, publish, workspace)
from tools.formal_projects import (ANTHROPIC, AXIOMS, digest, environment, git, module_file,
                                   reject_shadows, require)
from tools.formal_zeta import HEADERS, INTERVAL as CLOSURE_HASH, TARGETS, headers, project, select


def prepare(upstream, sources, graph):
    """Discard the original solution and every module outside the two import roots."""
    selected = select(upstream, graph)
    source = INTERVAL.source()
    result = INTERVAL.emit(source)
    out = result["emission"]
    name = module_file(selected.solution)
    paths = ["lean-toolchain", "lake-manifest.json", selected.config, *selected.extras,
             *map(module_file, selected.import_roots)]
    files = {p: sources[p] for p in paths if p != name}
    files[name] = out["code"].encode()
    require(files[name] not in sources.values(), "Original solution")
    marker = b"open scoped BigOperators"
    definitions = files["ChallengeDeps.lean"]
    require(definitions.count(marker) == 1
            and files["Challenge.lean"].count(definitions[definitions.index(marker):]) == 1,
            "Changed challenge definitions")
    imports = {m: graph[m] for m in selected.import_roots}
    imports[selected.solution] = ["Init", "Init", *INTERVAL.imports]
    generated = dict(path=INTERVAL.file, source=digest(source.encode()), original=digest(sources[name]),
                     emission=digest(files[name]), mir=digest(encode(result["mir"])),
                     imports=out["imports"], targets=out["names"], roundTrip=round_trip(source, out))
    return selected, files, imports, generated


def check_objects(path, files, packages, reference):
    """Put a real ISP object at a plausible zeta23 path without ever loading it."""
    require(file_hash(path) == reference, "Expected the pinned ISP control object")
    expected = {k: digest(v) for k, v in files.items()}
    with workspace(files, packages) as temp:
        fresh_sources(temp, packages, expected)
        shadow = temp / "Zeta23/Final.olean"
        shadow.write_bytes(path.read_bytes())
        require(file_hash(shadow) == reference, "Changed control object")
        try:
            fresh_sources(temp, packages, expected)
        except ValueError as error:
            require(str(error) == "Stale object or build directory Zeta23/Final.olean",
                    f"Unexpected control failure {error}")
            return str(error)
    raise ValueError("Foreign ISP object accepted")


def settings(root, upstream):
    return dict(environment(root, upstream), LEAN_NUM_THREADS="2")


class Interval(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not os.environ.get("LATH_FORMAL_MATH_ROOT"):
            raise ValueError("Provision the separate zeta23 pin in docs/formal-builds.md")
        cls.root = Path(os.environ["LATH_FORMAL_MATH_ROOT"]).resolve(strict=True)
        cls.upstream = project(cls.root)
        cls.env = settings(cls.root, cls.upstream)
        cls.inputs = cls.upstream.inputs(cls.root)
        graph = headers(cls.root, cls.upstream, cls.inputs, cls.env)
        cls.packages, cls.pins = cls.upstream.packages(cls.root, cls.inputs, cls.env)
        # No ISP object is permitted through a dependency search path either.
        for name in cls.pins:
            reject_shadows(cls.packages / name, ANTHROPIC.import_roots)
        selected, cls.files, cls.imports, generated = prepare(cls.upstream, cls.inputs, graph)
        cls.project = selected
        cls.output = output_directory("RP09")
        cls.log = []
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.path = stack.enter_context(workspace(cls.files, cls.packages))
        staged = fresh_sources(cls.path, cls.packages, {k: digest(v) for k, v in cls.files.items()})
        print("  pinned headers", len(graph), HEADERS, flush=True)
        print("  interval", len(selected.library), "upstream library modules plus ChallengeDeps",
              generated["targets"], flush=True)
        build = command(cls.path, cls.env, selected.build, cls.log, cls.output, timeout=21600)
        built = check_build(selected, build)
        cls.artifacts = objects(cls.path, selected.import_roots)
        cls.lean = lean_env(cls.path, cls.env)
        cls.record = dict(
            version=1, task="RP09", lath=git(ROOT, "rev-parse", "HEAD").decode().strip(),
            upstream=selected.revision, project=selected.directory, lean=selected.toolchain.lean,
            mathlib=selected.toolchain.mathlib, tools=selected.tools, lock=selected.manifest,
            packages=cls.pins, allowedAxioms=AXIOMS, headers=HEADERS, closure=CLOSURE_HASH,
            commands=cls.log, built=built, objects=cls.artifacts, staged=staged,
            inputs={k: digest(v) for k, v in cls.inputs.items()}, generated=generated,
            retained=[*selected.library, *selected.interfaces], controls={},
        )

    @classmethod
    def tearDownClass(cls):
        require(objects(cls.path, cls.project.import_roots) == cls.artifacts, "Changed project objects")
        require(cls.upstream.inputs(cls.root) == cls.inputs, "Changed upstream")
        require(cls.upstream.packages(cls.root, cls.inputs, cls.env) == (cls.packages, cls.pins),
                "Changed packages")
        require(settings(cls.root, cls.upstream) == cls.env, "Changed tools")
        publish(cls.record, cls.output)

    def test_interval(self):
        result = compare_interval(self.project, self.imports, self.path, self.env, self.log, self.output)
        self.assertEqual(result["observed"]["operands"], result["challenge"]["operands"])
        self.assertNotEqual(result["observed"]["operands"], result["cumulative"]["operands"])
        self.assertCountEqual(self.record["built"], self.project.import_roots)
        self.assertEqual((len(self.record["retained"]), len(self.artifacts)), (118, 120))
        self.record.update(result)

    def test_cumulative_is_a_different_theorem(self):
        source = INTERVAL.source()
        self.assertEqual(source.count("T, 2 * T"), 2)
        changed = source.replace("T, 2 * T", "0, T").replace("thmA₁", "thmA₁_cumulative")
        out = INTERVAL.emit(changed)["emission"]
        # A correct proof of the other problem passes Lean. Inspect the actual
        # checked type and require a mismatch even though the name is identical.
        def compare(row):
            claim = dict(row, instances=row["typeInstances"])
            with self.assertRaisesRegex(ValueError, "Changed zero-counting statement"):
                check_statement(claim)
            return check_statement(claim, cumulative=True)

        other = observe(self.lean, out["code"], TARGETS[:1], ["Challenge", "Solution", "Minimal.Main"],
                        label="Cumulative", spine=True, details=compare)
        [term] = other["terms"]
        self.assertEqual(term["type"]["core"], CUMULATIVE_TYPE)
        self.assertNotEqual(term["type"]["core"], INTERVAL_TYPE)
        self.assertEqual(term["application"]["head"], "Zeta23.thmA₁_cumulative")
        self.record["controls"]["cumulative"] = dict(source=digest(changed.encode()), checked=other,
                                                      rejected="Changed zero-counting statement")
        print("  correct cumulative proof rejected as interval", term["type"]["core"], flush=True)

    def test_foreign_objects(self):
        baseline = json.loads((ROOT / "docs/evidence/RP02-reference.json").read_bytes())
        reference = baseline["objects"]["Minimal.Main"]
        path = self.root / "anthropic/isp-hilbert-spaces/.lake/build/lib/lean/Minimal/Main.olean"
        reason = check_objects(path, self.files, self.packages, reference)
        with self.assertRaisesRegex(ValueError, "Wrong Lean compiler"):
            environment(self.root, ANTHROPIC)
        self.record["controls"]["isp"] = dict(original="Minimal.Main", object=reference, rejected=reason)
        print("  ISP pin and object rejected", reference, reason, flush=True)

    def test_import_boundary(self):
        for foreign in ("Solution", "Challenge", "Minimal.Main", "Zeta23.Unconditional"):
            source = INTERVAL.source().replace("import ", f"import {foreign}\nimport ", 1)
            with self.assertRaisesRegex(ValueError, "Forbidden import|module.import"):
                INTERVAL.emit(source)
            print("  forbidden import", foreign, flush=True)

    def test_strict_positivity_threshold_and_count(self):
        for label, old, new in [
            ("epsilon", "epsilon > 0", "epsilon ≥ 0"),
            ("threshold", "T ≥ threshold", "T > threshold"),
            ("count", "counted(T, 2 * T)", "distinctOnLine(T, 2 * T)"),
        ]:
            source = INTERVAL.source()
            self.assertEqual(source.count(old), 1)
            changed = source.replace(old, new)
            code = INTERVAL.emit(changed)["emission"]["code"]
            rejection = wrong_step(self.lean, code, "Type mismatch")
            self.record["controls"][label] = dict(old=old, new=new, source=digest(changed.encode()),
                                                   **rejection)
            print("  rejected", label, old, "→", new, flush=True)
