"""RP10 entry milestone. Keep every upstream library file in the evidence.

This suite checks the independently authored solution only. The separate RP10
qualification must also rebuild the project-local proof closure from Lath.
"""

from contextlib import ExitStack
import os
from pathlib import Path
import unittest

from tests.formal_audit import check_build, check_comparator, encode
from tests.formal_candidate import wrong_step
from tests.formal_interval import capture, prepare
from tests.formal_proofs import lean_env
from tests.formal_reference import (ROOT, command, fresh_sources, objects, output_directory,
                                    publish, workspace)
from tests.formal_results import RESULTS, audit_results
from tools.formal_projects import (ANTHROPIC, AXIOMS, digest, environment, git, reject_shadows,
                                   require)
from tools.formal_zeta import COMPLETE, HEADERS, TARGETS, headers, project


TASK = "RP10-entry"
# On the 4.33.0-rc2 pin the first changed bound fails while applying
# congrArg to the optimum identity. A generic type error is insufficient.
BOUND_MISMATCH = (
    "Application type mismatch: The argument\n"
    "  optimumAtOne\nhas type\n  Zeta23.ThmD.cStar 1 = cMT\n"
    "but is expected to have type\n  Zeta23.ThmD.cStar 1 = cMT + 1\n"
    "in the application\n  congrArg\n"
)


def settings(root, upstream):
    env = environment(root, upstream)
    require("PALOMAR_LANDRUN_BIN" in env, "Missing pinned zeta23 wrapper")
    return dict(env, LEAN_NUM_THREADS="1", LATH_ZETA_WRAPPER=env["COMPARATOR_LANDRUN"],
                COMPARATOR_LANDRUN=str(ROOT / "tests/zeta-landrun.sh"))


def compare(project, imports, path, env, log, output):
    other, reference, _ = capture(project, path, env, log, output, challenge=True)
    actual, shared, text = capture(project, path, env, log, output, challenge=False,
                                   proofs=RESULTS.claims)
    require(shared == reference, "Different checked definitions across environments")
    summary = audit_results(project, imports, path, actual, other, text)
    text = command(path, env, ["lake", "env", "comparator", project.config], log, output,
                   timeout=7200)
    comparator = check_comparator(project, text)
    for line in comparator["verdicts"]:
        print(" ", line, flush=True)
    return dict(**summary, definitions=shared, definitionsSHA256=digest(encode(shared)),
                comparator=comparator)


class Entry(unittest.TestCase):
    task = TASK
    build_timeout = 21600

    @classmethod
    def manuscripts(cls, files, generated):
        return files, generated

    @classmethod
    def staging(cls, files, generated):
        selected = cls.project
        staged = fresh_sources(cls.path, cls.packages, {k: digest(v) for k, v in files.items()})
        print("  entry", len(selected.targets), "targets over", len(selected.library),
              "upstream library modules plus ChallengeDeps", flush=True)
        return staged, [*selected.library, *selected.interfaces]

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
        for name in cls.pins:
            reject_shadows(cls.packages / name, ANTHROPIC.import_roots)
        selected, files, cls.imports, generated = prepare(cls.upstream, cls.inputs, graph,
                                                          RESULTS, complete=True)
        cls.project = selected
        files, generated = cls.manuscripts(files, generated)
        cls.output = output_directory(cls.task)
        cls.log = []
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.path = stack.enter_context(workspace(files, cls.packages))
        print("  pinned headers", len(graph), HEADERS, flush=True)
        staged, retained = cls.staging(files, generated)
        build = command(cls.path, cls.env, selected.build, cls.log, cls.output, timeout=cls.build_timeout)
        built = check_build(selected, build)
        cls.artifacts = objects(cls.path, selected.import_roots)
        cls.lean = lean_env(cls.path, cls.env)
        cls.record = dict(
            version=1, task=cls.task, lath=git(ROOT, "rev-parse", "HEAD").decode().strip(),
            upstream=selected.revision, project=selected.directory, lean=selected.toolchain.lean,
            mathlib=selected.toolchain.mathlib, tools=selected.tools, lock=selected.manifest,
            packages=cls.pins, allowedAxioms=AXIOMS, headers=HEADERS, closure=COMPLETE,
            commands=cls.log, built=built, objects=cls.artifacts, staged=staged,
            inputs={k: digest(v) for k, v in cls.inputs.items()}, generated=generated,
            retained=retained, controls={},
        )

    @classmethod
    def tearDownClass(cls):
        require(objects(cls.path, cls.project.import_roots) == cls.artifacts, "Changed project objects")
        require(cls.upstream.inputs(cls.root) == cls.inputs, "Changed upstream")
        require(cls.upstream.packages(cls.root, cls.inputs, cls.env) == (cls.packages, cls.pins),
                "Changed packages")
        require(settings(cls.root, cls.upstream) == cls.env, "Changed tools")
        publish(cls.record, cls.output)

    def test_altered_bound(self):
        original = RESULTS.source()
        old, new = "2 - 1 / cMT - epsilon", "2 - 1 / (cMT + 1) - epsilon"
        changed = original.replace(old, new, 1)
        self.assertNotEqual(changed, original)
        code = RESULTS.emit(changed)["emission"]["code"]
        rejection = wrong_step(self.lean, code, BOUND_MISMATCH)
        self.record["controls"]["constant"] = dict(old=old, new=new, source=digest(changed.encode()),
                                                    **rejection)
        print("  rejected altered constant in", TARGETS[6], flush=True)

    def test_import_boundary(self):
        for foreign in ("Solution", "Challenge", "Minimal.Main", "Zeta23.Final"):
            source = RESULTS.source().replace("import ", f"import {foreign}\nimport ", 1)
            with self.assertRaisesRegex(ValueError, "Forbidden import|module.import"):
                RESULTS.emit(source)
            print("  rejected import", foreign, flush=True)

    def test_missing_target(self):
        source = RESULTS.source()
        for name in TARGETS:
            with self.subTest(name=name):
                start = source.index(f"theorem {name}\n")
                end = source.index("\nend\n", start) + len("\nend\n")
                with self.assertRaisesRegex(ValueError, "Changed target roster"):
                    RESULTS.emit(source[:start] + source[end:])
        print("  rejected each single omission", len(TARGETS), flush=True)

    def test_targets(self):
        result = compare(self.project, self.imports, self.path, self.env, self.log, self.output)
        self.assertCountEqual(self.record["built"], self.project.import_roots)
        self.assertEqual((len(self.record["retained"]), len(self.artifacts)), (189, 191))
        self.assertEqual(tuple(result["upstreamProofs"]), TARGETS)
        self.record.update(result)
