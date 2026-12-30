"""RP10 • Replace the entire project-local proof closure of all seventeen targets."""

import json

from tests import qualification_zeta_entry as entry
from tests.formal_audit import encode
from tests.formal_candidate import lean_error
from tests.formal_complete import clean_root
from tests.formal_emission import EVIDENCE
from tests.formal_reference import file_hash
from tests.formal_zeta_library import observe
from tests.formal_zeta_rebuild import (LIBRARY, compare_entry, emit, reference, render,
                                      source_files)
from tools.formal_projects import digest, module_file, require
from tools.formal_zeta import TARGETS
from tools.recover_zeta import TACTIC


def earlier():
    path = EVIDENCE / "RP10-entry-candidate.json"
    checksum = file_hash(path)
    baseline = json.loads(path.read_bytes())
    require("report SHA256 " + checksum in (EVIDENCE / "RP10-entry.txt").read_text()
            and baseline["task"] == entry.TASK and baseline["version"] == 1
            and baseline["controls"]["constant"]["exit"] == 1
            and lean_error(baseline["controls"]["constant"]["error"], entry.BOUND_MISMATCH),
            "Unbound entry build")
    return baseline, checksum


def same_inputs(baseline, project, files, generated):
    """The entry build and the full replacement must start from identical inputs."""
    require(baseline["upstream"] == project.revision and baseline["lock"] == project.manifest
            and baseline["retained"] == [*project.library, *project.interfaces]
            and baseline["staged"] == {p: digest(data) for p, data in files.items()}
            and encode(baseline["generated"]) == encode(generated), "Different starting sources")
    require(set(baseline["objects"]) == set(baseline["built"]) == set(project.import_roots)
            and len(baseline["built"]) == len(project.import_roots)
            and tuple(baseline["comparator"]["targets"]) == TARGETS,
            "Different entry targets or objects")


class Complete(entry.Entry):
    task = "RP10"
    build_timeout = 43200

    @classmethod
    def manuscripts(cls, files, generated):
        cls.entry, cls.entry_hash = earlier()
        same_inputs(cls.entry, cls.project, files, generated)
        cls.library = reference(cls.project, cls.imports)
        cls.original = {p: cls.inputs[p] for p in files}
        return render(cls.project, files, generated, cls.imports, cls.library)

    @classmethod
    def staging(cls, files, generated):
        report = clean_root(cls.path, cls.packages, cls.project, cls.original, generated)
        require(len(report["generated"]) == 189 and report["retained"] == ["ChallengeDeps"],
                "Incomplete proof replacement")
        require(report["files"] == {p: digest(data) for p, data in files.items()},
                "Changed staged bytes")
        print("  fresh tree: 188 library modules and Solution generated, ChallengeDeps retained",
              flush=True)
        return report["files"], report["retained"]

    def test_replacements(self):
        generated = self.record["generated"]
        donor = "Zeta23.Final"

        def check(changed):
            clean_root(self.path, self.packages, self.project, self.original, changed)

        omitted = dict(generated)
        del omitted[donor]
        with self.assertRaisesRegex(ValueError, "Incomplete replacement roster"):
            check(omitted)
        original = generated[donor]["original"]
        receipt = dict(generated[donor], emission=original)
        with self.assertRaisesRegex(ValueError, "Original implementation"):
            check({**generated, donor: receipt})
        path = source_files(self.project)[TACTIC]
        source = path.read_text(encoding="utf-8")
        changed = source.replace("import Mathlib.", "import Zeta23.Final\nimport Mathlib.", 1)
        self.assertNotEqual(changed, source)
        with self.assertRaisesRegex(ValueError, "Foreign explicit import"):
            emit(TACTIC, changed, self.original[module_file(TACTIC)], self.imports[TACTIC], self.library)
        self.record["controls"]["replacements"] = dict(
            omitted=donor, donorSHA256=original, foreignImport=digest(changed.encode()))
        print("  rejected omitted module, original proof and extra library import", flush=True)

    def test_targets(self):
        for key in ("upstream", "project", "lean", "mathlib", "tools", "lock", "packages", "inputs",
                    "allowedAxioms", "headers", "closure"):
            self.assertEqual(encode(self.record[key]), encode(self.entry[key]), key)
        self.assertCountEqual(self.record["built"], self.project.import_roots)
        self.assertEqual((self.record["retained"], len(self.artifacts)), (["ChallengeDeps"], 191))
        result = entry.compare(self.project, self.imports, self.path, self.env, self.log, self.output)
        self.assertEqual(tuple(result["upstreamProofs"]), TARGETS)
        compare_entry(self.entry, result, self.library)
        self.record.update(result)
        observed = observe(self.project, self.path, self.env, self.log, self.output,
                           original_tactic=self.library["tactic"])
        self.assertEqual(digest(encode(observed)), LIBRARY)
        self.assertTrue(observed == self.library)
        self.assertEqual(observed["origins"], result["origins"])
        self.assertEqual(observed["targetSHA256"], result["audit"]["graphSHA256"])
        self.record.update(entrySHA256=self.entry_hash, librarySHA256=LIBRARY, physical={
            k: observed[k] for k in ("dependencies", "reachable", "recordsSHA256",
                                     "graphSHA256", "axiomsSHA256", "targetSHA256")
        })
        print("  matched entry proof bodies and fresh physical library inventory", LIBRARY, flush=True)
