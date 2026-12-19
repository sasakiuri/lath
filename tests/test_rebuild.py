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

    def test_paper_lock_uses_only_installed_cli(self):
        from unittest.mock import patch
        from tests.rebuild_offline import Walkthrough, paper

        walk = Walkthrough()
        walk.work = self.prefix
        article = walk.work / "Article"
        calls = []

        def invoke(command, root, *args, write=False):
            calls.append((command, root, args, write))
            if command == "doc":
                raise RuntimeError("stop before rendering")
            payload = b"test lock"
            (root / "lath.lock").write_bytes(payload)
            return {"result": {"verified": False, "order": ["Study.Base", "Study.Result"],
                               "lockSha256": paper.digest(payload)}}

        walk.cli = invoke
        with patch.object(paper.TypesettingTests, "run_probe",
                          side_effect=AssertionError("development probe used")):
            with self.assertRaisesRegex(RuntimeError, "stop before rendering"):
                walk.article()
        self.assertEqual(calls, [("build", article, ("--lock",), True),
                                 ("doc", article, (), False)])
        self.assertEqual((article / "Base.lath").read_bytes(), paper.BASE.encode())
        self.assertEqual((article / "Result.lath").read_bytes(), paper.RESULT.encode())

    def test_paper_snapshots_are_independent(self):
        import json
        from hashlib import sha256
        from tests.rebuild_offline import article_receipt

        def digest(s):
            return sha256(s.encode()).hexdigest()

        source = dict(version=1, manifestSha256=digest("manifest"), lockSha256=digest("lock"),
                      settings={}, settingsSha256=digest("{}"), environmentSha256=digest("env"),
                      revisions={"A.lath": digest("body")}, inputs={"B.bib": digest("bib")})
        build = dict(source, snapshot=digest("link"))
        inputs = digest(json.dumps(dict(source, mode="project"), sort_keys=True, separators=(",", ":")))
        doc = dict(snapshot=inputs, paperSnapshot=build["snapshot"], lockSha256=build["lockSha256"],
                   tex="text", texSha256=digest("text"))
        reply = dict(snapshot=inputs, revisions=source["revisions"], result=doc)
        self.assertEqual(article_receipt(build, reply)["snapshot"], digest("link"))
        self.assertEqual(reply["result"]["snapshot"], inputs)
        for key in doc:
            with self.subTest(key=key), self.assertRaises(ValueError):
                article_receipt(build, dict(reply, result={**doc, key: digest("wrong")}))
        for change in [dict(inputs={}), dict(revisions={}), dict(settings={"extra": True})]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                article_receipt({**build, **change}, reply)
        with self.assertRaises(ValueError):
            article_receipt(build, dict(reply, snapshot=digest("link")))
        with self.assertRaises(ValueError):
            article_receipt(build, dict(reply, revisions={}))

    def test_revocation_is_logged_and_stops_the_walkthrough(self):
        from contextlib import redirect_stderr
        import io
        import subprocess
        from unittest.mock import patch
        from tests.rebuild_offline import Walkthrough

        walk = Walkthrough()
        walk.prefix = walk.base = walk.home = walk.work = self.prefix
        (self.prefix / "calls").write_text("123 execve(trace) = 0\n")
        failed = subprocess.CompletedProcess([], 3, b'{"error":{"code":"evidence.revoked"}}', b"")
        capture = io.StringIO()
        with patch("tests.rebuild_offline.subprocess.run", return_value=failed) as launch:
            with self.assertRaises(AssertionError), redirect_stderr(capture):
                walk.invoke("lint", "Main.lath", "--json")
            launch.assert_called_once()
        for field in ("lint", "evidence.revoked", "stdout SHA-256", "123 execve(trace)"):
            self.assertIn(field, capture.getvalue())
