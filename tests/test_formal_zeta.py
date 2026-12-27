"""Offline controls for the isolated zeta23 development."""

from dataclasses import replace
import json
import unittest

from tools.formal_projects import ANTHROPIC, OPENAI, digest
from tools.formal_zeta import TARGETS, TOOLCHAIN, closure, select


class ZetaBoundary(unittest.TestCase):
    def test_distinct_compilers_and_tools(self):
        self.assertEqual(ANTHROPIC.toolchain, OPENAI.toolchain)
        self.assertEqual(ANTHROPIC.build, ["lake", "build"])
        self.assertEqual(OPENAI.build, ["lake", "build", OPENAI.solution, OPENAI.challenge])
        self.assertEqual(TOOLCHAIN.version, "4.33.0-rc2")
        for field in ("version", "lean", "mathlib", "directory"):
            self.assertNotEqual(getattr(TOOLCHAIN, field), getattr(ANTHROPIC.toolchain, field))
        self.assertEqual(len(set(TARGETS)), 17)
        self.assertEqual(TARGETS[:2], ("two_thirds_on_critical_line",
                                       "two_thirds_on_critical_line_cumulative"))
        tools = dict(TOOLCHAIN.tools)
        self.assertEqual(list(tools), list(ANTHROPIC.tools))
        for name, sha in tools.items():
            self.assertRegex(sha, "^[0-9a-f]{40}$")
            self.assertEqual(sha == ANTHROPIC.tools[name], name == "landrun")
        self.assertIsNone(ANTHROPIC.toolchain.landrun_wrapper)
        self.assertEqual(TOOLCHAIN.landrun_wrapper[0], "scripts/landrun-wrapper.sh")

    def test_foreign_lock_and_compiler(self):
        def manifest(chain):
            return json.dumps(dict(packages=[dict(name="mathlib", rev=chain.mathlib)])).encode()

        for given, error in [(ANTHROPIC.toolchain, "Unexpected Mathlib revision"),
                             (TOOLCHAIN, "Foreign Lean pin")]:
            data = manifest(given)
            fixture = replace(ANTHROPIC, toolchain=TOOLCHAIN, manifest=digest(data))
            with self.assertRaisesRegex(ValueError, error):
                fixture.validate({"lake-manifest.json": data,
                                  "lean-toolchain": b"leanprover/lean4:v4.34.1\n"})

    def test_screen_imports(self):
        graph = {"Zeta23.Final": ["Init", "Init", "Zeta23.Main", "Mathlib.Analysis.SpecialFunctions.Log.Basic"],
                 "Zeta23.Main": ["Mathlib", "Batteries.Tactic.Lemma"],
                 "Zeta23.Extra": ["Mathlib"]}
        self.assertEqual(list(closure(graph, "Zeta23.Final")), ["Zeta23.Final", "Zeta23.Main"])
        with self.assertRaisesRegex(ValueError, "Foreign header inventory"):
            select(ANTHROPIC, graph)
        for foreign in ("Zeta23.Missing", "Minimal.Main", "MathlibExtra", "Batteries.Tactic.Other"):
            changed = {**graph, "Zeta23.Main": [foreign]}
            with self.assertRaisesRegex(ValueError, "Unreviewed import"):
                closure(changed, "Zeta23.Final")
