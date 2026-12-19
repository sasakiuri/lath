"""Check the public section C inputs independently of the project linker."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile
import unittest

from benchmarks import public_project


class PublicProjectTests(unittest.TestCase):
    def test_diamond_and_domains(self):
        files = public_project.project()
        self.assertEqual(len(files), 56)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / "paper"
            public_project.write(root)
            with self.assertRaises(FileExistsError):
                public_project.write(root)
            self.assertEqual(files, {p.relative_to(root).as_posix(): p.read_text()
                                     for p in root.rglob("*") if p.is_file()})
        for suffix in ("M00.lath", "lath.toml"):
            self.assertEqual(files[f"vendor/Left/vendor/Base/{suffix}"],
                             files[f"vendor/Right/vendor/Base/{suffix}"])
        sources = {name.split("/")[-1]: source for name, source in files.items()
                   if name.endswith(".lath")}
        self.assertEqual(set(sources), {f"M{i:02d}.lath" for i in range(50)})
        self.assertTrue(sources["M03.lath"].startswith("import Left.M01\nimport Right.M02\n"))
        for i in (1, 2):
            self.assertTrue(sources[f"M0{i}.lath"].startswith("import Base.M00\n"))
        names = re.findall(r"^lemma (\w+)$", "".join(sources.values()), re.M)
        self.assertEqual(len(names), 1000)
        self.assertEqual(len(set(names)), 1000)
        self.assertEqual(Counter(re.match("[a-z]+", n)[0] for n in names),
                         {"logic": 200, "sets": 200, "natural": 200, "algebra": 200, "analysis": 200})
        batch = public_project.batch()
        self.assertEqual(batch.count("lemma "), 100)
        self.assertNotIn("import ", batch)

    def test_edits_preserve_claims_and_affect_exact_clients(self):
        files = public_project.project()
        for kind, target, affected in (("leaf", "M19", {"M19"}),
                                       ("dependency", "M10", {f"M{i}" for i in range(10, 20)})):
            users = {target}
            for i in range(3, 50):
                text = files[f"M{i:02d}.lath"]
                if any(f"import {name}\n" in text for name in users):
                    users.add(f"M{i:02d}")
            self.assertEqual(users, affected)
            original = files[target + ".lath"]
            previous = original
            for i in range(100):
                name, source = public_project.edit(kind, i)
                self.assertEqual(name, target + ".lath")
                self.assertNotEqual(previous, source)
                self.assertEqual(source == original, i % 2 == 1)
                self.assertEqual(re.sub(r"proof\n.*?\nend", "", source, flags=re.S),
                                 re.sub(r"proof\n.*?\nend", "", original, flags=re.S))
                previous = source
            for i in (-1, True, 100):
                with self.assertRaises(ValueError):
                    public_project.edit(kind, i)
        with self.assertRaises(ValueError):
            public_project.edit("unknown", 0)

    def test_pinned_sources(self):
        inventory = public_project.inventory()
        self.assertEqual(len(inventory), 61)
        self.assertEqual(sha256(json.dumps(inventory, sort_keys=True).encode()).hexdigest(),
                         "d4ff62cf066c99d49665a9a21263b5e5fbfdbcbd55b2c41f0a0ddf9f82ed7bbb")
