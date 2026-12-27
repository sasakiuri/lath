"""Small offline controls for the external project boundary."""

import os
from pathlib import Path
import tempfile
import unittest

from tools.formal_projects import ANTHROPIC, OPENAI, check_tree, git, reject_shadows


class ProjectBoundary(unittest.TestCase):
    def test_disjoint_inventories(self):
        self.assertNotEqual(OPENAI.manifest, ANTHROPIC.manifest)
        self.assertEqual((len(OPENAI.library), len(ANTHROPIC.library)), (28, 11))
        self.assertNotIn("nanoda", OPENAI.tools)
        self.assertIn("nanoda", ANTHROPIC.tools)
        for project in (OPENAI, ANTHROPIC):
            self.assertEqual(len(set(project.targets)), 3)
            self.assertEqual(len(project.import_roots), len(set(project.import_roots)))
            self.assertIn(project.solution, project.modules)
            self.assertNotIn(project.challenge, project.modules)
            with self.assertRaisesRegex(ValueError, "Foreign lock"):
                project.validate({"lake-manifest.json": b"{}"})

    def test_foreign_project_artifacts(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            reject_shadows(package, ANTHROPIC.import_roots)
            path = package / ".lake/build/lib/lean/Minimal/Main.olean"
            path.parent.mkdir(parents=True)
            path.write_bytes(b"original")
            with self.assertRaisesRegex(ValueError, "Shadow module Minimal.Main"):
                reject_shadows(package, ANTHROPIC.import_roots)

    def test_only_reviewed_patch_applies(self):
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            git(package, "init", "-q")
            source = package / "Example.lean"
            source.write_text("-- published\n")
            git(package, "add", "Example.lean")
            original = git(package, "write-tree").decode().strip()
            check_tree(package, original, None, os.environ)
            source.write_text("-- compatible\n")
            patch = git(package, "diff")
            with self.assertRaisesRegex(ValueError, "Unexpected dependency edits"):
                check_tree(package, original, None, os.environ)
            check_tree(package, original, patch, os.environ)
            self.assertEqual(git(package, "diff"), patch)
            (package / "Extra.lean").write_text("-- unexpected\n")
            with self.assertRaisesRegex(ValueError, "Unexpected dependency edits"):
                check_tree(package, original, patch, os.environ)
            # A clean Git index alone is insufficient when the worktree changed.
            self.assertEqual(git(package, "write-tree").decode().strip(), original)
