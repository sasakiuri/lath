"""OA09 • Check the strict seven-eighths claim on OpenAI's own Lean pin."""

from contextlib import ExitStack
import os
from pathlib import Path
import unittest

from tests.formal_audit import check_build, explicit_tree
from tests.formal_candidate import wrong_step
from tests.formal_large import build_fresh
from tests.formal_nonvanishing import (SUPPORT, ZETA, ZETA_CORE, audit_nonvanishing,
                                       capture, check_statement, operands, prepare)
from tests.formal_proofs import lean_env, observe
from tests.formal_reference import ROOT, fresh_sources, objects, output_directory, publish, workspace
from tools.formal_nonvanishing import (CHALLENGE, EXCLUDED, HEADERS, REACHED, ROSTER, SOLUTION,
                                       TARGET, inventory, project)
from tools.formal_projects import AXIOMS, OPENAI, digest, environment, git, module_file, require


def settings(root, upstream):
    return dict(environment(root, upstream), LEAN_NUM_THREADS="2")


class Nonvanishing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not os.environ.get("LATH_FORMAL_MATH_ROOT"):
            raise ValueError("Provision OpenAI DirichletL as described in docs/formal-builds.md")
        cls.root = Path(os.environ["LATH_FORMAL_MATH_ROOT"]).resolve(strict=True)
        cls.upstream = project(cls.root)
        env = settings(cls.root, cls.upstream)
        cls.env = env
        cls.inputs = cls.upstream.inputs(cls.root)
        selected, graph = inventory(cls.root, cls.upstream, cls.inputs, env)
        cls.packages, cls.pins = cls.upstream.packages(cls.root, cls.inputs, env)
        cls.project, files, cls.headers, generated = prepare(cls.upstream, cls.inputs, graph)
        require(cls.project == selected, "Inconsistent project selection")
        cls.output = output_directory("OA09")
        cls.log = []
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.path = stack.enter_context(workspace(files, cls.packages))
        staged = fresh_sources(cls.path, cls.packages, {k: digest(v) for k, v in files.items()})
        print("  pinned headers", len(graph), HEADERS, "packages", len(cls.pins), flush=True)
        print("  staged", len(selected.modules), "including", generated["module"],
              generated["emittedSHA256"], flush=True)
        text = build_fresh(selected, cls.path, env, cls.log, cls.output)
        built = check_build(selected, text)
        cls.artifacts = objects(cls.path, selected.import_roots)
        cls.lean = lean_env(cls.path, env)
        cls.record = dict(
            version=1, task="OA09", lath=git(ROOT, "rev-parse", "HEAD").decode().strip(),
            upstream=selected.revision, project=selected.directory, lean=selected.toolchain.lean,
            mathlib=selected.toolchain.mathlib, tools=selected.tools, lock=selected.manifest,
            config=selected.config, configSHA256=selected.config_hash, packages=cls.pins,
            allowedAxioms=AXIOMS, headers=HEADERS, closure=REACHED, roster=ROSTER,
            commands=cls.log, built=built, objects=cls.artifacts, staged=staged,
            inputs={k: digest(v) for k, v in cls.inputs.items()}, generated=generated,
            retained=[m for m in selected.modules if m != SOLUTION], controls={},
        )

    @classmethod
    def tearDownClass(cls):
        require(objects(cls.path, cls.project.import_roots) == cls.artifacts, "Changed objects")
        require(cls.upstream.inputs(cls.root) == cls.inputs, "Changed upstream sources")
        require(cls.upstream.packages(cls.root, cls.inputs, cls.env) == (cls.packages, cls.pins),
                "Changed external packages")
        require(settings(cls.root, cls.upstream) == cls.env, "Changed tools")
        publish(cls.record, cls.output)

    def test_entry(self):
        challenge, _ = capture(self.project, self.path, self.lean, self.log, self.output, challenge=True)
        actual, text = capture(self.project, self.path, self.lean, self.log, self.output, challenge=False)
        report = audit_nonvanishing(self.project, self.headers, self.path, actual, challenge, text)
        self.assertEqual(self.project.targets, (TARGET,))
        self.assertEqual(report["observed"]["operands"], report["challenge"]["operands"])
        self.assertEqual(report["observed"]["core"], ZETA_CORE)
        self.assertCountEqual(self.record["built"], self.project.import_roots)
        self.assertEqual((len(self.record["retained"]), len(self.artifacts)), (2923, 2925))
        self.record.update(report)

    def test_import_boundary(self):
        for foreign in [SOLUTION, CHALLENGE, OPENAI.solution, *sorted(EXCLUDED)]:
            if foreign != SOLUTION:
                self.assertNotIn(foreign, self.project.modules)
            source = ZETA.source().replace("import ", f"import {foreign}\nimport ", 1)
            with self.assertRaisesRegex(ValueError, "Forbidden import|module.import"):
                ZETA.emit(source)
        name = module_file(SOLUTION)
        self.assertNotEqual(self.record["inputs"][name], self.record["staged"][name])
        self.assertEqual(self.record["staged"][name], self.record["generated"]["emittedSHA256"])
        self.assertNotIn(name, [module_file(m) for m in self.record["retained"]])
        print("  rejected original, challenge, Daugavet and unreachable Hecke imports", flush=True)

    def test_non_strict(self):
        source = ZETA.source()
        self.assertEqual(source.count(" < realPart(s)"), 1)
        changed = source.replace(" < realPart(s)", " ≤ realPart(s)")
        code = ZETA.emit(changed)["emission"]["code"]
        rejection = wrong_step(self.lean, code, "mismatch")
        self.assertIn("bound", rejection["error"])
        self.assertIn("≤", rejection["error"])
        self.assertIn("<", rejection["error"])
        self.record["controls"]["weak"] = dict(source=digest(changed.encode()), **rejection)
        print("  the strict theorem cannot consume the weak hypothesis", flush=True)

    def test_pole_exclusion(self):
        source = ZETA.source()
        self.assertEqual(source.count("  show "), 1)
        changed = source.replace("  show ", "  assume _ : s ≠ 1\n  show ")
        code = ZETA.emit(changed)["emission"]["code"]

        def compare(row):
            with self.assertRaisesRegex(ValueError, "Changed zeta statement"):
                check_statement(dict(row, instances=row["typeInstances"]))
            shape = explicit_tree(row["typeExpr"])
            self.assertEqual(shape, operands(pole=True))
            return shape

        other = observe(self.lean, code, [TARGET], [SOLUTION, CHALLENGE, *sorted(EXCLUDED)],
                        label="Pole", spine=True, details=compare)
        [term] = other["terms"]
        self.assertNotEqual(term["type"]["core"], ZETA_CORE)
        self.assertEqual(term["application"]["head"], SUPPORT + "zeta_nonzero")
        self.record["controls"]["pole"] = dict(source=digest(changed.encode()), checked=other,
                                               rejected="Changed zeta statement")
        print("  valid Lean proof of a weaker claim rejected", term["type"]["core"], flush=True)
