"""Adversarial controls for the Linux rebuild comparison."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from tools import install, qualify, rebuild


class RebuildTests(unittest.TestCase):
    def setUp(self):
        self.prefix = Path(self.enterContext(TemporaryDirectory()))
        self.host = self.prefix / "bin/lath"
        self.host.parent.mkdir()
        self.host.write_bytes(b"original")
        self.host.chmod(0o755)
        self.notice = self.prefix / "share/licenses/name"
        self.notice.parent.mkdir(parents=True)
        self.notice.write_text("notice")
        self.checksums()
        self.first = rebuild.inventory(self.prefix)

    def checksums(self):
        lines = [f"{install.digest(p)}  {p.relative_to(self.prefix)}\n" for p in (self.host, self.notice)]
        (self.prefix / "SHA256SUMS").write_text("".join(lines))

    def test_bytes_modes_and_names(self):
        rebuild.compare(self.first, rebuild.inventory(self.prefix))
        self.host.chmod(0o644)
        with self.assertRaises(ValueError):
            rebuild.compare(self.first, rebuild.inventory(self.prefix))
        self.host.chmod(0o755)
        for field in (self.host, self.notice):
            with self.subTest(field=field):
                original = field.read_bytes()
                field.write_bytes(original + b"!")
                with self.assertRaises(ValueError):
                    rebuild.inventory(self.prefix)
                self.checksums()
                with self.assertRaises(ValueError):
                    rebuild.compare(self.first, rebuild.inventory(self.prefix))
                field.write_bytes(original)
                self.checksums()
        (self.prefix / "extra").mkdir()
        with self.assertRaises(ValueError):
            rebuild.compare(self.first, rebuild.inventory(self.prefix))

    def test_reject_links_and_unlisted_files(self):
        extra = self.prefix / "other"
        extra.symlink_to(self.host)
        with self.assertRaisesRegex(ValueError, "object"):
            rebuild.inventory(self.prefix)
        extra.unlink()
        extra.hardlink_to(self.host)
        with self.assertRaisesRegex(ValueError, "alias"):
            rebuild.inventory(self.prefix)
        extra.unlink()
        extra.write_text("unlisted")
        with self.assertRaisesRegex(ValueError, "changed"):
            rebuild.inventory(self.prefix)

    def test_runtime_notices(self):
        self.assertEqual(set(install.RUNTIME_NOTICES), {
            "mimalloc/LICENSE", "libuv/LICENSE", "libuv/LICENSE-extra",
            "libuv/tree-license.txt", "libuv/inet-license.txt", "Lean-runtime.txt",
        })
        for name, pin in install.RUNTIME_NOTICES.items():
            relative = "docs/licenses/" + name
            for suite in ("A05", "Q01"):
                self.assertIn(relative, qualify.SUITES[suite].inputs)
            self.assertEqual(install.digest(install.ROOT / relative), pin)
            with self.assertRaisesRegex(ValueError, "Changed artifact"):
                install.copy(self.notice, self.prefix / "substitution" / name, expected=pin)

    def test_recipe_mismatch(self):
        import json

        lock = json.loads((install.ROOT / "docs/release/linux-build.json").read_bytes())
        args = [lock[key] for key in ("tools", "profile", "dependencies")]
        self.assertEqual(rebuild.check_recipe(install.ROOT, *args), lock)
        for field in range(len(args)):
            replacement = args.copy()
            replacement[field] = {}
            with self.assertRaises(ValueError):
                rebuild.check_recipe(install.ROOT, *replacement)
