"""P02. Independently reproduce the package graph, byte pins and lock encoding."""

from copy import deepcopy
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import tomllib
import unittest

from tests.qualification_modules import BINARY, snapshot, unique
from tests.qualification_settings import ADVISORIES, ROOT


IMPORTS = ROOT / "crates/lath/package-imports.sha256"
APPROVED = "378fa31d37152d3a9162f532bd712522f869c58633eecc20521dd77b93ee79c8"
ORDER = "vendor/Order"
SHIFT = "vendor/Shift"
BASE = "vendor/Prelude"
MISMATCH = "package.lock_mismatch"
FOUNDATION = ["Classical.choice", "Quot.sound", "propext"]
RUST = """
    configured_inputs_cannot_escape_the_inventory
    edit_withdraws_a_failed_link_diagnostic
    failed_publication_restores_original_metadata
    publication_budget_includes_replacement_bytes
    published_inputs_are_reopened_before_commit
    rollback_preserves_concurrent_replacements
    diamond_paths_require_identical_packages
    interrupted_initialization_is_recoverable
    qualified_and_local_imports_are_distinct
    same_bytes_replaced_inputs_are_detected
    stale_inputs_block_publication
    unsafe_entries_are_never_opened
""".split()


def canonical(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def digest(data):
    return sha256(data).hexdigest()


def hash_file(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def manifest(name, version="1.0.0", **dependencies):
    result = f'schema = 1\n[package]\nname = "{name}"\nversion = "{version}"\n'
    if dependencies:
        result += "[dependencies]\n"
        for dep, path in dependencies.items():
            result += f'{dep} = {{ path = "{path}", version = "1.0.0" }}\n'
    return result


def diamond():
    files = {
        "lath.toml": manifest("Study", Shift=SHIFT, Order=ORDER),
        "Result.lath": "import Shift.Bounds\nimport Order.Bounds\n"
                       "define result : ℕ = Order.Bounds.value + Shift.Bounds.value\n",
    }
    for name, path, op in [("Order", ORDER, "+ 1"), ("Shift", SHIFT, "* 2")]:
        files.update({
            f"{path}/lath.toml": manifest(name, Prelude=BASE),
            f"{path}/Bounds.lath": "import Prelude.Seed\n"
                                   f"define value : ℕ = Prelude.Seed.seed {op}\n",
            f"{path}/{BASE}/lath.toml": manifest("Prelude"),
            f"{path}/{BASE}/Seed.lath": "private define hidden : ℕ = 1\r\n"
                                        "define seed : ℕ = hidden + 1\r\n",
            f"{path}/{BASE}/data/π.bin": b"\0\xff\r\n",
        })
    return files


def environment():
    """Expected distribution, independently from the Rust environment record."""
    return {
        "compiler": {"name": "lath-preview", "version": "0.1.0", "sha256": hash_file(BINARY)},
        "adapter": {"version": 2, "mainSha256": hash_file(ROOT / "backends/lean/Main.lean"),
                    "searchSha256": hash_file(ROOT / "backends/lean/Search.lean")},
        "protocol": {"version": 2, "sha256": hash_file(ROOT / "docs/protocol.md")},
        "toolchain": {"lean": "leanprover/lean4:v4.19.0",
                      "leanSha256": hash_file(ROOT / "lean-toolchain"),
                      "rustSha256": hash_file(ROOT / "rust-toolchain.toml")},
        "mathlib": {"commit": "c44e0c8ee63ca166450922a373c7409c5d26b00b",
                    "manifestSha256": hash_file(ROOT / "lake-manifest.json"),
                    "lakefileSha256": hash_file(ROOT / "lakefile.toml")},
        "imports": {"roots": ["Lean", "backends.lean.Search", "Mathlib.Data.Real.Basic"],
                    "count": 1945, "sha256": APPROVED},
        "platform": "linux-x86_64-gnu",
        "policy": {"foundation": FOUNDATION, "additional": [], "trustLevel": 0},
        "options": {"autoImplicit": False, "Elab.async": False, "closure": 1},
        "paperTools": [],
    }


def identity(root):
    raw = (root / "lath.toml").read_bytes()
    data = tomllib.loads(raw.decode())
    deps = data.get("dependencies", {})
    settings = {
        "schema": 1, "package": data["package"], "dependencies": deps,
        "encoding": "UTF-8", "environment": "pinned", "formatter": "canonical",
        "foundation": FOUNDATION, "budget": 512, "budgetOverride": None, "depth": 8,
        "advisories": dict.fromkeys(ADVISORIES, "warning"), "testCases": None,
        "bibliography": None,
    }
    return {
        **data["package"], "manifestSha256": digest(raw),
        "settingsSha256": digest(canonical(settings)),
        "dependencies": [dict(name=name, **deps[name]) for name in sorted(deps)],
    }


def expected_lock(root):
    """Use an explicit list of the four known dependency occurrences."""
    packages = []
    for paths, names in (
        ([ORDER], ["Bounds.lath"]),
        ([f"{ORDER}/{BASE}", f"{SHIFT}/{BASE}"], ["Seed.lath", "data/π.bin"]),
        ([SHIFT], ["Bounds.lath"]),
    ):
        owner = root / paths[0]
        files = {name: hash_file(owner / name) for name in names}
        packages.append(dict(identity(owner), paths=paths, files=files))
    return dict(version=1, root=identity(root), environment=environment(), packages=packages)


def mutations(lock):
    """Mutate one slot at a time, including all compound slots and array elements."""
    def visit(path, node):
        items = node.items() if isinstance(node, dict) else enumerate(node)
        for key, content in items:
            yield (*path, key), content
            if isinstance(content, (dict, list)):
                yield from visit((*path, key), content)

    for path, field in visit((), lock):
        for kind in ("missing", "changed", "wrong_type"):
            changed = deepcopy(lock)
            parent = changed
            for key in path[:-1]:
                parent = parent[key]
            if kind == "missing":
                del parent[path[-1]]
            elif kind == "wrong_type":
                parent[path[-1]] = None
            elif isinstance(field, list):
                parent[path[-1]].append(field[0] if field else "unexpected")
            elif isinstance(field, dict):
                parent[path[-1]]["unexpected"] = True
            elif isinstance(field, str):
                parent[path[-1]] = ("1" if field.startswith("0") else "0") + field[1:]
            elif type(field) is bool:
                parent[path[-1]] = not field
            else:
                parent[path[-1]] += 1
            yield path, kind, canonical(changed) + b"\n"


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(TemporaryDirectory()))
        self.root = self.base / "Study"
        self.root.mkdir()
        self.lock = self.root / "lath.lock"
        self.file = self.root / "Result.lath"
        self.manifest = self.root / "lath.toml"
        self.lean = Path(shutil.which("lean")).resolve()
        self.env = {"PATH": str(self.lean.parent), "HOME": str(self.base)}

    def write(self, files, root=None):
        for key, source in files.items():
            file = (root or self.root) / key
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(source.encode() if isinstance(source, str) else source)

    def run_cli(self, args, *, request=None, error=None, env=None, cwd=None):
        before = snapshot(self.base)
        result = subprocess.run(
            [BINARY, *args], input=canonical(request) if request else b"",
            cwd=cwd or self.base, env=self.env | (env or {}), capture_output=True, timeout=120,
        )
        if error or (args[0] != "init" and "--lock" not in args):
            self.assertEqual(before, snapshot(self.base), "Unauthorized filesystem change")
        self.assertEqual(result.stderr, b"")
        self.assertEqual(result.returncode, (3 if error == "package.environment" else 2)
                         if error else 0, result.stdout[:600])
        reply = json.loads(result.stdout, object_pairs_hook=unique)
        if error:
            self.assertEqual(set(reply), {"error"})
            message = reply["error"]["message"]
            self.assertTrue(message)
            if isinstance(error, str):
                self.assertEqual(message.split(":")[0], error, message)
            return message
        self.assertIs(reply["complete"], True)
        self.assertIs(reply["verified"], False)
        self.assertEqual(reply["proofState"], "unchecked")
        self.assertEqual(reply["version"], 1)
        self.assertRegex(reply["snapshot"], r"^[a-f0-9]{64}$")
        fields = {k: v for k, v in reply.items() if k not in ("snapshot", "paths")}
        self.assertEqual(reply["snapshot"], digest(canonical(fields)))
        return reply

    def build(self, root=None, *, refresh=False, **options):
        root = root or self.root
        reply = self.run_cli(["build", root, *(["--lock"] if refresh else [])], **options)
        if not options.get("error"):
            raw = (root / "lath.lock").read_bytes()
            self.assertEqual(reply["lockSha256"], digest(raw))
            self.assertEqual(raw, canonical(reply["lock"]) + b"\n")
            self.assertNotIn(str(self.base).encode(), raw)
        return reply

    def project(self, target=None, *, error=None, **request):
        return self.run_cli(["project"], error=error, request={
            "target": str(target or self.file), **request,
        })

    def test_active_environment(self):
        """An unapproved executable cannot bless a fresh lock or a read."""
        self.write({"lath.toml": manifest("Study"), "Result.lath": "define one : ℕ = 1\n"})
        self.build(refresh=True)
        substitute = self.base / "different/bin"
        substitute.mkdir(parents=True)
        fake = substitute / "lean"
        fake.write_text('#!/bin/sh\nprintf unexpected > "$HOME/ran"\nexit 1\n')
        fake.chmod(0o755)
        for override in ({"PATH": str(substitute)}, {"PATH": str(self.base)},
                         {"LEAN_PATH": str(self.base)}, {"LEAN_SYSROOT": str(self.base)}):
            for update in (False, True):
                with self.subTest(override=override, refresh=update):
                    self.build(refresh=update, error="package.environment", env=override)

        # A correct native binary with a missing, then altered, transitive
        # object fails in the actual sysroot. Never edit the installed tree.
        shutil.copy2(self.lean, fake)
        name = "lib/lean/Init.olean"
        for data in (None, b"damaged"):
            if data is not None:
                self.write({name: data}, substitute.parent)
            message = self.build(refresh=True, error="package.environment",
                                 env={"PATH": str(substitute)})
            self.assertIn(name, message)
        self.assertFalse((self.base / "ran").exists())

    def test_child_lock(self):
        self.write({"lath.toml": manifest("Study", Order=ORDER),
                    "Result.lath": "import Order.Bounds\ndefine two : ℕ = one + 1\n",
                    f"{ORDER}/lath.toml": manifest("Order"),
                    f"{ORDER}/Bounds.lath": "define one : ℕ = 1\n"})
        child = self.root / ORDER
        original = self.build(child, refresh=True)
        first = self.build(refresh=True)
        self.assertEqual(first["lock"]["packages"][0]["files"]["lath.lock"],
                         original["lockSha256"])
        (child / "lath.lock").write_text("{}\n")
        self.build(error=MISMATCH)
        self.build(refresh=True, error=MISMATCH)
        self.build(child, refresh=True)
        self.assertEqual(self.build(), first)

    def test_conflicts(self):
        self.write(diamond())
        for replacement in (
            {f"{SHIFT}/lath.toml": manifest("NotShift")},
            {f"{SHIFT}/lath.toml": manifest("Shift", "2.0.0", Prelude=BASE)},
            {f"{SHIFT}/{BASE}/lath.toml": manifest("Prelude", "2.0.0"),
             f"{SHIFT}/lath.toml": manifest("Shift", Prelude=BASE).replace(
                 'version = "1.0.0" }', 'version = "2.0.0" }')},
            {f"{SHIFT}/{BASE}/Seed.lath": "define seed : ℕ = 0\n"},
            {f"{SHIFT}/{BASE}/data/π.bin": b"other"},
        ):
            with self.subTest(paths=list(replacement)):
                self.write(replacement)
                self.build(refresh=True, error="package.conflict")
                self.write(diamond())
        self.write({f"{ORDER}/lath.toml": manifest("Order", Study=BASE),
                    f"{ORDER}/{BASE}/lath.toml": manifest("Study")})
        self.build(refresh=True, error="package.cycle")

    def test_dependency_changes(self):
        self.write(diamond())
        first = self.build(refresh=True)
        for key, data in (("Seed.lath", b"-- new\n"), ("data/π.bin", b"#"),
                          ("lath.toml", b"# comment\n"), ("extra.txt", b"new file"),
                          ("data/π.bin", None)):
            with self.subTest(key=key, data=data):
                for owner in [ORDER, SHIFT]:
                    file = self.root / owner / BASE / key
                    if data is None:
                        file.unlink()
                    else:
                        file.write_bytes((file.read_bytes() if file.exists() else b"") + data)
                self.build(error=MISMATCH)
                self.project(error=MISMATCH)
                if key == "extra.txt":
                    for owner in (ORDER, SHIFT):
                        (self.root / owner / BASE / key).unlink()
                self.write(diamond())
        (self.root / ORDER / "new.bin").write_bytes(b"\x00")
        self.build(error=MISMATCH)
        updated = self.build(refresh=True)
        self.assertNotEqual(updated["lockSha256"], first["lockSha256"])
        self.assertEqual(updated["lock"]["packages"][0]["files"]["new.bin"], digest(b"\x00"))

    def test_init(self):
        initial = self.run_cli(["init", self.root])
        self.assertEqual(tomllib.loads(self.manifest.read_text()),
                         dict(schema=1, package=dict(name="Study", version="0.1.0")))
        expected = dict(version=1, environment=environment(), root=identity(self.root), packages=[])
        self.assertEqual(self.lock.read_bytes(), canonical(expected) + b"\n")
        self.assertEqual(initial["lockSha256"], hash_file(self.lock))
        self.assertEqual(initial["manifestSha256"], hash_file(self.manifest))
        self.assertEqual(self.build()["lock"], expected)
        self.run_cli(["init", self.root], error="project.exists")
        saved = self.lock.read_bytes()
        self.lock.unlink()
        self.run_cli(["init", self.root], error="project.exists")
        self.lock.write_bytes(saved)
        self.manifest.unlink()
        self.run_cli(["init", self.root], error="project.exists")
        self.build(error="package.manifest")
        self.lock.unlink()
        self.root.rename(self.base / "not-an-identifier")
        root = self.base / "not-an-identifier"
        self.run_cli(["init", root], error=True)
        self.run_cli(["init", root, "--name", "Renamed"])
        self.assertEqual(identity(root)["name"], "Renamed")
        self.assertEqual(self.build(root)["lock"]["root"], identity(root))

    def test_lock_mutations(self):
        self.write(diamond())
        self.build(error=MISMATCH)
        self.project(error=MISMATCH)
        self.build(refresh=True)
        exact = expected_lock(self.root)
        original = self.lock.read_bytes()
        self.assertEqual(original, canonical(exact) + b"\n")
        count = 0
        for path, kind, data in mutations(exact):
            with self.subTest(path=path, fault=kind):
                self.assertNotEqual(data, original)
                self.lock.write_bytes(data)
                self.build(error=MISMATCH)
                count += 1
        self.assertEqual(count, 288)
        print("P02 single-field lock mutations", count)
        swapped = deepcopy(exact)
        swapped["root"]["dependencies"].reverse()
        for raw in (canonical(swapped) + b"\n", b"", b"\xff", b"{}\n", original[:-1], original[:-7], original + b"\n",
                    b'{"version":1,' + original[1:], json.dumps(exact, indent=2).encode(),
                    canonical(dict(exact, extra=1)) + b"\n"):
            with self.subTest(size=len(raw)):
                self.lock.write_bytes(raw)
                self.build(error=MISMATCH)
                self.project(error=MISMATCH)

    def test_namespace(self):
        self.write(diamond())
        self.build(refresh=True)
        original = self.file.read_bytes()
        for first, command, error in (
            ("Prelude.Seed", "Prelude.Seed.seed", "module.missing"),
            ("Order.Bounds", "Shift.Bounds.value", "module.unbound"),
            ("Order.Bounds", "Prelude.Seed.hidden", "module.unbound"),
            ("Order.Bounds\nimport Shift.Bounds", "value", "module.ambiguous"),
        ):
            with self.subTest(reference=command):
                self.file.write_text(f"import {first}\ndefine result : ℕ = {command}\n")
                self.build(error=error)
        self.file.write_bytes(original)
        member = self.root / ORDER / "Bounds.lath"
        member.write_text("import Prelude.Seed\ndefine value : ℕ = Prelude.Seed.hidden\n")
        self.build(refresh=True, error="module.private")

    def test_paths(self):
        self.write(diamond())
        self.build(refresh=True)
        outside = self.base / "elsewhere"
        outside.write_text("not a package input")
        for kind in ("symlink", "hardlink", "fifo", "nested", "case"):
            with self.subTest(kind=kind):
                path = self.root / ORDER / "extra"
                if kind == "symlink":
                    path.symlink_to(outside)
                elif kind == "hardlink":
                    path.hardlink_to(outside)
                elif kind == "fifo":
                    os.mkfifo(path)
                elif kind == "nested":
                    path = self.root / ORDER / "vendor/lath.lock"
                    path.write_bytes(b"{}")
                else:
                    path = self.root / ORDER / "bounds.lath"
                    path.write_bytes(b"")
                self.build(refresh=True, error="package.unsafe_path")
                path.unlink()
        for path in ("../outside", str(self.base), "vendor//Order", "vendor/./Order"):
            with self.subTest(path=path):
                self.manifest.write_text(manifest("Study", Order=path))
                self.build(refresh=True, error="package.manifest")
        self.write(diamond())
        self.lock.unlink()
        self.lock.symlink_to(outside)
        self.build(error=True)
        self.build(refresh=True, error=True)

    def test_publication(self):
        self.write({"Result.lath": "define answer : ℕ = 42\n"})
        original = snapshot(self.base)[self.file]
        writers = [self.enterContext(subprocess.Popen(
            [BINARY, "init", self.root, "--name", name], cwd=self.base, env=self.env,
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )) for name in ("WriterA", "WriterB")]
        winners = []
        for proc, name in zip(writers, ("WriterA", "WriterB"), strict=True):
            output, err = proc.communicate(timeout=180)
            self.assertEqual(err, b"")
            result = json.loads(output, object_pairs_hook=unique)
            if proc.returncode == 0:
                winners.append(name)
                self.assertEqual(result["paths"], ["lath.toml", "lath.lock"])
            else:
                self.assertEqual(proc.returncode, 2)
                self.assertTrue(result["error"]["message"].startswith("project.exists:"))
        self.assertEqual(len(winners), 1)
        self.assertEqual(identity(self.root)["name"], winners[0])
        self.assertEqual(self.build()["lock"]["root"], identity(self.root))
        self.assertEqual(snapshot(self.base)[self.file], original)
        self.assertEqual(set(self.root.iterdir()), {self.file, self.lock, self.manifest})
        stable = snapshot(self.base)
        self.build(refresh=True)
        self.assertEqual(snapshot(self.base), stable, "Matching lock was replaced")

    def test_relocation(self):
        files = diamond()
        self.write(files)
        second = self.base / "elsewhere"
        self.write(dict(reversed(files.items())), second)
        report = self.build(refresh=True)
        self.assertEqual(report["lock"], expected_lock(self.root))
        self.assertEqual(report, self.build(second, refresh=True, cwd=self.root / ORDER))
        self.assertEqual(report, self.project())
        self.assertEqual(report, self.project(second / "Result.lath", root=str(second)))
        self.assertEqual(self.lock.read_bytes(), (second / "lath.lock").read_bytes())
        self.assertEqual(report["order"],
                         ["Prelude.Seed", "Order.Bounds", "Shift.Bounds", "Study.Result"])
        self.assertEqual(report["revisions"],
                         {k: hash_file(self.root / k) for k in files if k.endswith(".lath")})
        self.assertEqual(report["inputs"], {"Result.lath": hash_file(self.file)})
        modules = report["modules"]
        self.assertEqual([m["name"] for m in modules], report["order"])
        self.assertEqual(modules[0]["path"], f"{ORDER}/{BASE}/Seed.lath")
        self.assertEqual([m["imports"] for m in modules], [
            [], ["Prelude.Seed"], ["Prelude.Seed"], ["Shift.Bounds", "Order.Bounds"],
        ])
        self.assertEqual(modules[-1]["declarations"][0]["closure"], [
            "Order.Bounds.value", "Prelude.Seed.hidden", "Prelude.Seed.seed", "Shift.Bounds.value",
        ])
        self.assertEqual(report["artifacts"], [
            {"module": m["name"], "sha256": digest(canonical(m))} for m in modules
        ])
        self.assertEqual(report["environmentSha256"], digest(canonical(environment())))
        self.assertNotIn(str(self.base), json.dumps(report))

    def test_rust_controls(self):
        result = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--lib", "packages::tests::",
             "--", "--test-threads=1"], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=360, cwd=ROOT, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        self.assertEqual(len(set(RUST)), 12)
        self.assertCountEqual(
            [s for s in result.stdout.splitlines() if s.startswith("test ") and " ... " in s],
            [f"test packages::tests::{name} ... ok" for name in RUST],
        )
        self.assertIn(f"{len(RUST)} passed; 0 failed; 0 ignored", result.stdout)

    def test_snapshot(self):
        self.write({
            "lath.toml": manifest("Study") + '[test]\ncases = ["tests/a.json"]\n'
                                             '[paper]\nbibliography = "sources.bib"\n',
            "tests/a.json": b"[]\n", "sources.bib": b"one\n",
            "Result.lath": "define one : ℕ = 1\n",
        })
        report = self.build(refresh=True)
        original = snapshot(self.base)[self.lock]
        override = self.project(budget=0)
        self.assertEqual(override["settings"]["budgetOverride"], 0)
        self.assertNotEqual(override["settingsSha256"], report["settingsSha256"])
        self.assertNotEqual(override["snapshot"], report["snapshot"])
        self.assertEqual(override["lock"], report["lock"])
        for name in ("Result.lath", "tests/a.json", "sources.bib"):
            with self.subTest(name=name):
                path = self.root / name
                path.write_bytes(b"\n" + path.read_bytes())
                after = self.build()
                self.assertEqual(after["lock"], report["lock"])
                self.assertNotEqual(after["snapshot"], report["snapshot"])
                self.assertEqual(after["inputs"][name], hash_file(path))
                self.assertEqual(snapshot(self.base)[self.lock], original)
                report = after
        self.manifest.write_bytes(self.manifest.read_bytes().replace(b"\n", b"\r\n"))
        self.build(error=MISMATCH)
        refreshed = self.build(refresh=True)
        self.assertEqual(report["settingsSha256"], refreshed["settingsSha256"])
        self.assertNotEqual(report["lockSha256"], refreshed["lockSha256"])

    def test_standalone(self):
        self.write({"Result.lath": "define one : ℕ = 1\n"})
        report = self.project()
        self.assertEqual(report["origin"], "standalone")
        self.assertEqual(report["order"], ["Result"])
        self.assertEqual(report["environmentSha256"], digest(canonical(environment())))
        for field in ("lock", "manifestSha256", "lockSha256"):
            self.assertIsNone(report[field])
        for name in ("LATH.LOCK", "Lath.toml", "laTh.toML", "lath.LocK"):
            with self.subTest(orphan=name):
                alias = self.root / name
                alias.write_bytes(b"{}")
                self.project(error="package.unsafe_path")
                alias.unlink()
        self.lock.write_bytes(b"{}")
        self.assertIn("missing", self.project(error=True))
        self.manifest.write_text(manifest("Study"))
        self.project(error=MISMATCH)
        for name in ("LATH.TOML", "LatH.LoCk"):
            with self.subTest(alongside=name):
                alias = self.root / name
                alias.touch()
                self.project(error="package.unsafe_path")
                alias.unlink()
        self.manifest.write_text(manifest("Study") + "\n[policy]\nallow = true\n")
        self.project(error=True)
        self.build(refresh=True, error="package.manifest")

    def test_toolchain(self):
        """Check file commitments before reading metadata with the pinned Lean."""
        self.assertEqual(hash_file(IMPORTS), APPROVED)
        prefix = self.lean.parents[1]
        self.assertEqual(self.lean, prefix / "bin/lean")
        actual = set()
        for line in IMPORTS.read_text().splitlines():
            expected, name = line.split("  ")
            self.assertNotIn(name, actual)
            actual.add(name)
            path = (ROOT if name.startswith(".lake/") else prefix) / name
            self.assertEqual(path, path.resolve())
            self.assertEqual(hash_file(path), expected, name)
        self.assertEqual(len(actual), 1949)
        self.assertEqual({p for p in actual if not p.endswith(".olean")}, {
            "bin/lean", "lib/lean/libInit_shared.so", "lib/lean/libleanshared_1.so",
            "lib/lean/libleanshared.so",
        })
        lake = json.loads((ROOT / "lake-manifest.json").read_bytes())
        paths = [f".lake/packages/{p['name']}/.lake/build/lib/lean"
                 for p in reversed(lake["packages"])]
        paths.extend([".lake/build/lib/lean", str(prefix / "lib/lean")])
        # Use the compiler's distribution only to run this fixed metadata
        # reader. Never invoke Lake or execute imported project code.
        result = subprocess.run([self.lean, "--run", "tests/package_imports.lean", *paths],
                                cwd=ROOT, env={}, text=True, capture_output=True, timeout=180)
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout[:500])
        self.assertEqual(result.stderr, "")
        imports = [p.removeprefix(f"{prefix}/") for p in result.stdout.splitlines()]
        self.assertCountEqual(imports, [p for p in actual if p.endswith(".olean")])
