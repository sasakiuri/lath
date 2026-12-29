"""Offline controls for the isolated zeta23 development."""

from dataclasses import replace
import json
import unittest

from tests.formal_origins import checked_occurrences, effective_modules, physical_driver
from tools.formal_projects import ANTHROPIC, OPENAI, digest
from tools.formal_zeta import TARGETS, TOOLCHAIN, closure, select
from tools.recover_zeta import TACTIC, notice, relative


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

    def test_physical_proof_copies(self):
        raw = {"A": {"declarations": ["f.eq_1", "proof"]},
               "B": {"declarations": ["f.eq_1", "harmonic.eq_1"]}}
        a = dict(module="A", owned=raw["A"]["declarations"], copies=[])
        b = dict(module="B", owned=[], copies=[["f.eq_1", "A"], ["harmonic.eq_1", "Mathlib.H"]])
        graph = {"f.eq_1": dict(kind="theorem", module="A"),
                 "harmonic.eq_1": dict(kind="theorem", module="Mathlib.H")}

        def check(rows, targets=("proof",), deps=graph):
            return effective_modules(raw, map(json.dumps, rows), targets, deps)

        modules, audit = check([b, a])
        self.assertEqual(modules["B"]["declarations"], [])
        self.assertEqual(audit["copies"]["f.eq_1"], dict(owner="A", copies=["B"]))
        self.assertEqual((audit["groups"], audit["occurrences"], audit["owned"]), (1, 4, 2))
        self.assertEqual(check([a, b]), (modules, audit))
        self.assertEqual(len(raw["B"]["declarations"]), 2)
        for rows in ([a], [b, b], [a, dict(b, copies=b["copies"][:1])],
                     [a, dict(b, copies=[["f.eq_1", "B"], b["copies"][1]])],
                     [a, dict(b, copies=[["f.eq_1", "Challenge"], b["copies"][1]])],
                     [a, dict(b, owned=["f.eq_1"], copies=b["copies"][1:])],
                     [a, dict(b, copies=b["copies"] + b["copies"][:1])],
                     [a, dict(b, copies=[b["copies"][0], ["harmonic.eq_1", "A"]])]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                check(rows)
        with self.assertRaisesRegex(ValueError, "Unexpected copy"):
            check([a, b], targets=["f.eq_1"])
        for false in [dict(kind="theorem", module="B"), dict(kind="def", module="A")]:
            with self.assertRaisesRegex(ValueError, "Dependency disagrees"):
                check([a, b], deps={"f.eq_1": false})

    def test_checked_export(self):
        proof = dict(kind="theorem", parameters=[], type="t", values=["p"],
                     unsafe=False, partial=False)
        records = {"A": {"f": proof}, "B": {"f": proof, "g": proof}}
        origins = dict(copies={"f": dict(owner="A", copies=["B"]),
                               "g": dict(owner="Mathlib.Example", copies=["B"])})
        self.assertEqual(set(checked_occurrences(records, origins)), {"f", "g"})
        for changed in [dict(kind="definition"), dict(parameters=["u"]), dict(type="T"),
                        dict(values=["q"]), dict(unsafe=True), dict(partial=True)]:
            foreign = {"A": {"f": dict(proof, **changed)}, "B": records["B"]}
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "Different copy"):
                checked_occurrences(foreign, origins)
        with self.assertRaisesRegex(ValueError, "Missing or unexpected"):
            checked_occurrences(dict(records, A={}), origins)
        with self.assertRaisesRegex(ValueError, "Unrecorded"):
            checked_occurrences(records, dict(copies={}))
        driver = physical_driver("Solution", ("A", "B", "Solution"))
        self.assertIn("let copies ← Lath.Origins.verifiedCopies modules\n"
                      "  Lath.Declarations.inspect modules copies", driver)
        with self.assertRaisesRegex(ValueError, "Invalid local roster"):
            physical_driver("Solution", ("A", "A", "Solution"))

    def test_keep_project_and_port_notices_off_the_term_path(self):
        header = ("/-\nCopyright Anthropic\n-/\n"
                  "/-\nCopyright Example contributors\nLicense and credit\n-/\n")
        for start in ("import Base", "module\n\npublic import Base"):
            code = (header + start + "\ntheorem notSource : True := True.intro\n").encode()
            for module in ("Zeta23.Test.Port", TACTIC):
                text = notice(module, code)
                self.assertIn("-- Copyright Anthropic\n", text)
                self.assertIn("-- Copyright Example contributors\n-- License and credit\n", text)
                self.assertTrue(all(line.startswith("--") for line in text.splitlines()))
                self.assertNotIn("notSource", text)
                self.assertNotIn("import Base", text)
                if module == TACTIC:
                    self.assertIn("Only the imports", text)
                else:
                    self.assertIn(ANTHROPIC.revision, text)
        with self.assertRaisesRegex(ValueError, "Missing upstream notice"):
            notice("Zeta23.Test", b"import Base\n-- Copyright\n")
        self.assertEqual(relative("Zeta23.Test.Port").as_posix(), "Zeta23/Test/Port.lath")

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
