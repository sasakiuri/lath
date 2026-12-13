"""P01. Resolve independent public projects against handwritten name and edge inventories."""

from hashlib import sha256
from itertools import permutations
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
from tempfile import TemporaryDirectory
import unittest


BINARY = Path(__file__).resolve().parents[1] / "target/release/lath-preview"
MANIFEST = 'schema = 1\n[package]\nname = "Study"\nversion = "1.0.0"\n'
SIMPLE = "define one : ℕ = 1\n"
DIAMOND = {
    "Base.lath": "private define hidden : ℕ = 0\ndefine seed : ℕ = hidden + 1\n",
    "Left.lath": "import Base\ndefine left : ℕ = seed + 1\n",
    "Right.lath": "import Base\ndefine right : ℕ = Base.seed * 2\n",
    "work/Entry.lath": (
        "module Study.Result\r\nimport Right\r\nimport Left\r\n"
        '-- π\r\ndefine result : ℕ = Left.left + right\r\n'
    ),
}


def snapshot(base):
    """Keep the caller's directory, siblings and link targets read-only."""
    files = {}
    for path in [base, *base.rglob("*")]:
        info = path.lstat()
        data = None
        if stat.S_ISREG(info.st_mode):
            data = path.read_bytes()
        elif stat.S_ISLNK(info.st_mode):
            data = path.readlink()
        files[path] = (info.st_ino, info.st_mode, info.st_mtime_ns, info.st_ctime_ns, data)
    return files


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate response key")
    return result


class ModuleTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(TemporaryDirectory()))
        self.root = self.base / "Project"
        self.root.mkdir()
        self.write({"lath.toml": MANIFEST})

    def write(self, files):
        for path, source in files.items():
            target = self.root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.encode() if isinstance(source, str) else source)
        return list(files)

    def probe(self, paths, *, root=None, error=None):
        root = self.root if root is None else root
        request = {"root": str(root), "files": list(paths)}
        before = snapshot(self.base)
        result = subprocess.run(
            [BINARY, "modules"], input=json.dumps(request).encode(), cwd=self.base,
            capture_output=True, timeout=10,
        )
        self.assertEqual(snapshot(self.base), before, "Resolution changed the project")
        self.assertEqual(result.stderr, b"")
        self.assertEqual(result.returncode, 2 if error else 0, result.stdout[:1024])
        report = json.loads(result.stdout, object_pairs_hook=unique)
        if error:
            self.assertEqual(set(report), {"error"})
            self.assertEqual(report["error"]["message"].split(":")[0], error)
            return
        self.assertIs(type(report["version"]), int)
        self.assertEqual(report["version"], 1)
        self.assertIs(report["verified"], False)
        self.assertIs(report["complete"], True)
        self.assertEqual(report["instanceOwner"], "lath.catalog.v1")
        self.assertEqual(report["manifestSha256"], sha256((root / "lath.toml").read_bytes()).hexdigest())
        self.assertNotIn(str(self.base).encode(), result.stdout)
        self.assertRegex(report["fingerprint"], r"^[0-9a-f]{64}$")
        snapshot_data = {k: v for k, v in report.items() if k != "fingerprint"}
        canonical = json.dumps(snapshot_data, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        self.assertEqual(report["fingerprint"], sha256(canonical.encode()).hexdigest())
        modules = report["modules"]
        self.assertEqual(report["order"], [unit["name"] for unit in modules])
        self.assertEqual(len(set(report["order"])), len(paths))
        self.assertCountEqual([row["path"] for row in modules], paths)
        seen = set()
        for unit in modules:
            raw = (root / unit["path"]).read_bytes()
            self.assertEqual(unit["revision"], sha256(raw).hexdigest())
            self.assertTrue(set(unit["imports"]) <= seen)
            seen.add(unit["name"])
            for ref in unit["references"]:
                start, end = ref["span"]
                self.assertTrue(0 <= start < end <= len(raw))
                self.assertEqual(raw[start:end].decode(), ref["name"])
            declarations = unit["declarations"]
            self.assertEqual(unit["exports"], [d["id"] for d in declarations if d["exported"]])
            for decl in declarations:
                self.assertEqual(decl["id"], unit["name"] + "." + decl["name"])
                self.assertIs(type(decl["exported"]), bool)
                self.assertIn(decl["visibility"], ("public", "private"))
                self.assertTrue(set(decl["dependencies"]) <= set(decl["closure"]))
                for field in ("dependencies", "closure"):
                    self.assertEqual(decl[field], sorted(set(decl[field])))
        return report

    def test_diamond(self):
        paths = self.write(DIAMOND)
        other = self.base / "Relocated"
        shutil.copytree(self.root, other)
        report = self.probe(paths)
        self.assertEqual(report["order"], ["Base", "Left", "Right", "Study.Result"])
        base, left, right, result = report["modules"]
        self.assertEqual(base["exports"], ["Base.seed"])
        self.assertEqual(left["imports"], ["Base"])
        self.assertEqual(right["imports"], ["Base"])
        self.assertEqual(result["imports"], ["Right", "Left"])
        self.assertEqual(result["exports"], ["Study.Result.result"])
        self.assertEqual([(r["name"], r["target"]) for r in result["references"]],
                         [("Left.left", "Left.left"), ("right", "Right.right")])
        expected = {
            "Base.hidden": ([], []),
            "Base.seed": (["Base.hidden"], ["Base.hidden"]),
            "Left.left": (["Base.seed"], ["Base.hidden", "Base.seed"]),
            "Right.right": (["Base.seed"], ["Base.hidden", "Base.seed"]),
            "Study.Result.result": (
                ["Left.left", "Right.right"],
                ["Base.hidden", "Base.seed", "Left.left", "Right.right"],
            ),
        }
        self.assertEqual(
            {d["id"]: (d["dependencies"], d["closure"])
             for module in report["modules"] for d in module["declarations"]}, expected,
        )
        for order in permutations(paths):
            with self.subTest(order=order):
                self.assertEqual(self.probe(order), report)
                self.assertEqual(self.probe(order, root=other), report)
        self.write({"Base.lath": DIAMOND["Base.lath"].replace("= 0", "= 1")})
        changed = self.probe(paths)
        self.assertNotEqual(changed["fingerprint"], report["fingerprint"])
        self.assertEqual(changed["modules"][-1]["revision"], result["revision"])

    def test_cycles(self):
        for graph in (
            {"A": "A"}, {"A": "B", "B": "A"}, {"A": "B", "B": "C", "C": "A", "D": "B"},
        ):
            files = {f"{key}.lath": f'import {dep}\nprose "No proof use"\n'
                     for key, dep in graph.items()}
            for order in permutations(self.write(files)):
                with self.subTest(order=order):
                    self.probe(order, error="module.cycle")
        self.probe(self.write({"A.lath": "import Missing\n" + SIMPLE}), error="module.missing")
        self.probe(self.write({"A.lath": "import B\nimport B\n" + SIMPLE,
                               "B.lath": 'prose "Empty API"\n'}), error="module.duplicate_import")

    def test_import_order(self):
        paths = self.write({
            "Z.lath": "define z : ℕ = 0\n",
            "A.lath": "import B\ndefine a : ℕ = b\n",
            "B.lath": "define b : ℕ = 1\n",
            "C.lath": "import Z\nimport A\ndefine c : ℕ = z + a\n",
        })
        first = self.probe(paths)
        self.assertEqual(first["order"], ["B", "A", "Z", "C"])
        self.assertEqual(first["modules"][-1]["imports"], ["Z", "A"])
        self.write({"C.lath": "import A\nimport Z\ndefine c : ℕ = z + a\n"})
        second = self.probe(paths)
        self.assertEqual(second["modules"][-1]["imports"], ["A", "Z"])
        self.assertNotEqual(second["fingerprint"], first["fingerprint"])
        for name in ("b", "B.b", "A.b"):
            with self.subTest(name=name):
                self.write({"C.lath": f"import A\ndefine c : ℕ = {name}\n"})
                self.probe(paths, error="module.unbound")

    def test_exports(self):
        original = (
            "export last\nexport first\npublic define first : ℕ = 0\n"
            "define omitted : ℕ = 1\nprivate define secret : ℕ = 2\n"
            "define last : ℕ = first + omitted\n"
        )
        paths = self.write({"Values.lath": original})
        module, = self.probe(paths)["modules"]
        self.assertEqual(module["exports"], ["Values.first", "Values.last"])
        self.assertEqual([(d["name"], d["visibility"], d["exported"]) for d in module["declarations"]],
                         [("first", "public", True), ("omitted", "public", False),
                          ("secret", "private", False), ("last", "public", True)])
        for extra, code in (
            ("export first\n", "module.duplicate_export"),
            ("export secret\n", "module.private_export"),
            ("export nobody\n", "module.unknown_export"),
        ):
            with self.subTest(extra=extra):
                self.probe(self.write({"Values.lath": extra + original}), error=code)
        self.write({"Values.lath": original})
        self.probe(paths + self.write({"User.lath": "import Values\nexport last\n" + SIMPLE}),
                   error="module.unknown_export")

    def test_namespace(self):
        paths = self.write({
            "Data/Nat/Order.lath": "define successor(n : ℕ) = n + 1\n",
            "Article.lath": (
                "module Paper.Bounds\nimport Data.Nat.Order\n"
                "define two : ℕ = Data.Nat.Order.successor(successor 0)\n"
            ),
        })
        first, second = self.probe(paths)["modules"]
        self.assertEqual(first["name"], "Data.Nat.Order")
        self.assertEqual(first["declarations"][0]["signature"], "ℕ → ℕ")
        self.assertEqual(second["name"], "Paper.Bounds")
        self.assertEqual(second["path"], "Article.lath")
        self.assertEqual(second["declarations"][0]["dependencies"], ["Data.Nat.Order.successor"])
        self.assertEqual([r["target"] for r in second["references"]],
                         ["Data.Nat.Order.successor"] * 2)
        for text, code in (
            ("module Data.Nat.Order\n" + SIMPLE, "module.duplicate"),
            ("import data.Nat.Order\n" + SIMPLE, "module.missing"),
            ("import Data.Nat.Order\ndefine bad : ℕ = Successor 0", "module.unbound"),
            ("define early : ℕ = later\ndefine later : ℕ = 0", "module.unbound"),
            ("define loop : ℕ = loop", "module.unbound"),
            (SIMPLE * 2, "module.duplicate_declaration"),
            ('module Broken.\n' + SIMPLE, "module.syntax"),
        ):
            with self.subTest(text=text):
                self.write({"Article.lath": text})
                self.probe(paths, error=code)

    def test_ambiguity(self):
        paths = self.write({"A.lath": "define x : ℕ = 0\n", "B.lath": "define x : ℕ = 1\n"})
        for imports in ("import A\nimport B\n", "import B\nimport A\n"):
            source = imports + "define total : ℕ = A.x + B.x\n"
            user = self.write({"Use.lath": source})
            report = self.probe(paths + user)
            use = report["modules"][-1]
            self.assertEqual(use["declarations"][0]["dependencies"], ["A.x", "B.x"])
            self.assertEqual([r["target"] for r in use["references"]], ["A.x", "B.x"])
            self.write({"Use.lath": source.replace("B.x", "x")})
            self.probe(paths + user, error="module.ambiguous")
        third = self.write({"C.lath": "define x : ℕ = 2\n"})
        self.write({"Use.lath": "import A\nimport B\nimport C\ndefine total : ℕ = x\n"})
        self.probe(paths + third + user, error="module.ambiguous")
        for body in ("define x : ℕ = 0", "define f(x : ℕ) = x", "lemma t\nshow ∀ x : ℕ, x = x\n"
                     "proof\ntake x\nby reflexivity\nend"):
            with self.subTest(body=body):
                self.write({"Use.lath": "import A\n" + body})
                self.probe(paths + user, error="module.capture")

    def test_paper_and_conjecture(self):
        statement = "show ∀ n : ℕ, n = n\n"
        claim = "conjecture question\n" + statement + "end\n"
        files = self.write({
            "Ideas.lath": claim,
            "Draft.lath": "import Ideas\nreference Ideas.question\n",
        })
        result = self.probe(files)
        self.assertEqual(result["modules"][-1]["references"][0]["target"], "Ideas.question")
        for name in ("question", "Ideas.question"):
            for use in ("lemma answer\n" + statement + "proof\nby " + name + "\nend\n",
                        "define mistaken : ℕ = " + name + "\n"):
                self.write({"Draft.lath": "import Ideas\n" + use})
                self.probe(files, error="proof.conjecture")
        self.write({"Draft.lath": "import Ideas\nequation question : ∀ x : ℕ, x = x\n"})
        self.probe(files, error="module.capture")
        self.write({"Draft.lath": claim + "lemma answer\n" + statement + "proof\nby question\nend\n"})
        self.probe(["Draft.lath"], error="proof.conjecture")

    def test_private_references(self):
        identity = "show ∀ n : ℕ, n = n\n"
        private = "private lemma localProof\n" + identity + "proof\ntake n\nby reflexivity\nend\n"
        source = (
            "export publicFact\nprivate define hidden : ℕ = 0\n"
            "define internal : ℕ = 0\n" + private +
            "theorem publicFact\n" + identity + "proof\nby localProof\nend\n"
        )
        proof = "lemma use\n" + identity + "proof\nby Source.publicFact\nend\n"
        paths = self.write({"Source.lath": source, "User.lath": "import Source\n" + proof})
        owner, user = self.probe(paths)["modules"]
        self.assertEqual(owner["exports"], ["Source.publicFact"])
        self.assertEqual(owner["declarations"][-1]["form"], "theorem")
        self.assertEqual(owner["declarations"][-1]["type"], "Proof")
        self.assertIn("∀ n : ℕ, n = n", owner["declarations"][-1]["signature"])
        self.assertEqual(user["declarations"][0]["dependencies"], ["Source.publicFact"])
        self.assertEqual(user["declarations"][0]["closure"], ["Source.localProof", "Source.publicFact"])
        for name in ("hidden", "internal", "Source.hidden", "Source.internal"):
            with self.subTest(name=name):
                self.write({"User.lath": f"import Source\ndefine stolen : ℕ = {name}\n"})
                self.probe(paths, error="module.private")
        for name in ("localProof", "Source.localProof"):
            for body in (proof.replace("Source.publicFact", name), f"reference {name}\n"):
                with self.subTest(body=body):
                    self.write({"User.lath": "import Source\n" + body})
                    self.probe(paths, error="module.private")
        for name in ("hidden", "internal"):
            with self.subTest(name=name):
                leaked = source.replace(identity + "proof\nby localProof",
                                        f"show {name} = {name}\nproof\nby reflexivity")
                self.probe(self.write({"Source.lath": leaked}), error="module.signature_leak")

    def test_structure_ownership(self):
        functions = (
            "define lift(n : ℕ) : ℝ = (↑n : ℝ)\n"
            "define square(x : ℝ) = x × x\n"
            "define add(n : ℕ) = n + 1\n"
        )
        source = "import Functions\ndefine image(n : ℕ) : ℝ = Functions.square(lift(add n))\n"
        paths = self.write({"Functions.lath": functions, "User.lath": source})
        first, second = self.probe(paths)["modules"]
        lift, square, add = first["declarations"]
        self.assertEqual(lift["type"], "ℕ → ℝ")
        self.assertEqual(square["type"], "ℝ → ℝ")
        self.assertEqual(add["type"], "ℕ → ℕ")
        self.assertEqual(lift["structures"], [["↑", "ℕ", "ℝ"]])
        self.assertEqual(square["structures"], [["*", "ℝ", "ℝ", "ℝ"]])
        self.assertEqual(add["structures"], [["+", "ℕ", "ℕ", "ℕ"]])
        image, = second["declarations"]
        self.assertEqual(image["dependencies"], ["Functions.add", "Functions.lift", "Functions.square"])
        self.assertCountEqual(image["structures"], [
            ["apply", "ℕ → ℕ", "ℕ", "ℕ"], ["apply", "ℕ → ℝ", "ℕ", "ℝ"],
            ["apply", "ℝ → ℝ", "ℝ", "ℝ"],
        ])
        for op in ("*", "·"):
            self.write({"Functions.lath": functions.replace("×", op)})
            equivalent = self.probe(paths)["modules"][0]["declarations"]
            self.assertEqual(equivalent[1]["structures"], square["structures"])
        for expression in ("Functions.square n", "lift (lift n)", "lift n + n", "(↑(lift n) : ℝ)"):
            with self.subTest(expression=expression):
                self.write({"User.lath": "import Functions\ndefine bad(n : ℕ) : ℝ = " + expression})
                self.probe(paths, error="type.mismatch")
        self.write({"User.lath": source.replace("import Functions\n",
                                                "import Functions\ninstance localAddition\n")})
        self.probe(paths, error="module.syntax")

    def test_file_identity(self):
        paths = self.write({"Tree/File.lath": "module Stable\n" + SIMPLE})
        first = self.probe(paths)
        self.write({"lath.toml": MANIFEST.replace("1.0.0", "1.0.1")})
        updated = self.probe(paths)
        self.assertEqual(updated["modules"], first["modules"])
        self.assertNotEqual(updated["fingerprint"], first["fingerprint"])
        self.write({"lath.toml": MANIFEST})
        self.assertEqual(self.probe(paths), first)
        self.probe(paths * 2, error="module.duplicate_file")
        self.write({"Tree/file.lath": "module Another\n" + SIMPLE})
        self.probe(paths + ["Tree/file.lath"], error="module.duplicate_file")
        moved = self.probe(self.write({"Other.lath": "module Stable\n" + SIMPLE}))
        self.assertEqual(moved["order"], first["order"])
        self.assertEqual(moved["modules"][0]["revision"], first["modules"][0]["revision"])
        self.assertNotEqual(moved["fingerprint"], first["fingerprint"])
        self.write({"Tree/File.lath": "module Stable\r\n" + SIMPLE.replace("\n", "\r\n")})
        self.assertNotEqual(self.probe(paths)["fingerprint"], first["fingerprint"])
        self.probe([], error="module.empty")
        self.probe(["Missing.lath"], error="module.missing_file")
        self.probe(self.write({"Bad.lath": b"\xff\xfe\0"}), error="module.encoding")
        self.probe(self.write({"Bad.lath": b""}), error="module.syntax")
        self.probe([f"M{i}.lath" for i in range(4097)], error="module.limit")
        self.probe(["a" * 4096 + ".lath"], error="module.limit")
        self.probe(self.write({"Large.lath": "--" + "x" * (4 * 1024 * 1024)}), error="module.limit")

    def test_path_boundaries(self):
        self.write({"Safe.lath": SIMPLE, "Tree/Leaf.lath": SIMPLE})
        outside = self.base / "Other.lath"
        outside.write_text(SIMPLE)
        (self.root / "Alias.lath").symlink_to(outside)
        (self.root / "Local.lath").symlink_to(self.root / "Safe.lath")
        (self.root / "Broken.lath").symlink_to(self.root / "Absent.lath")
        (self.root / "Link").symlink_to(self.root / "Tree", target_is_directory=True)
        (self.root / "Hard.lath").hardlink_to(outside)
        (self.root / "Dir.lath").mkdir()
        os.mkfifo(self.root / "Pipe.lath")
        for name in ("", ".", "..", "../Other.lath", "./Safe.lath", "Tree/../Safe.lath",
                     "Tree/./Leaf.lath", "Tree//Leaf.lath", "Tree/Leaf.lath/", "Tree\\Leaf.lath",
                     "C:/Safe.lath", "C:Safe.lath", "//server/Leaf.lath", str(outside),
                     str(self.root / "Safe.lath"), "Dir.lath", "Alias.lath", "Hard.lath",
                     "Broken.lath", "Link/Leaf.lath", "Local.lath", "Pipe.lath", "Safe.lean",
                     "Safe.lath\0", "π.lath", "dot.value.lath", "by.lath", "1bad.lath"):
            with self.subTest(path=name):
                self.probe([name], error="module.unsafe_path")
        alias = self.base / "Alias"
        alias.symlink_to(self.root, target_is_directory=True)
        self.probe(["Safe.lath"], root=alias, error="module.unsafe_path")
        lock = self.root / "lath.lock"
        lock.symlink_to(outside)
        self.probe(["Safe.lath"], error="module.unsafe_path")
        lock.unlink()
        nested = self.root / "Tree"
        for marker, data in (("lath.lock", "orphan"), ("lath.toml", MANIFEST), ("lath.toml", "bad")):
            with self.subTest(marker=marker, data=data):
                (nested / marker).write_text(data)
                self.probe(["Tree/Leaf.lath"], error="module.project")
                (nested / marker).unlink()
        (nested / "lath.toml").symlink_to(self.root / "lath.toml")
        self.probe(["Tree/Leaf.lath"], error="module.unsafe_path")
        (self.root / "lath.toml").write_text("bad")
        self.probe(["Safe.lath"], error="module.project")
        (self.root / "lath.toml").unlink()
        self.probe(["Safe.lath"], error="module.project")

    def test_read_only(self):
        # Module resolution must leave the project and its surrounding directory
        # untouched on success, an unsupported command and a failing import.
        self.write({"lath.lock": "The lock format belongs to P02.\n", "Build.sh": "exit 17\n"})
        paths = self.write({"Main.lath": '-- #eval is inert\nprose "import Missing"\n' + SIMPLE})
        self.probe(paths)
        self.write({"Main.lath": '#eval "unsupported"\n' + SIMPLE})
        self.probe(paths, error="module.syntax")
        self.write({"Main.lath": "import Missing\n" + SIMPLE})
        self.probe(paths, error="module.missing")
