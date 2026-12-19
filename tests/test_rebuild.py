"""Adversarial controls for the Linux rebuild comparison."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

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
        lock = json.loads((install.ROOT / "docs/release/linux-build.json").read_bytes())
        args = [lock[key] for key in ("tools", "profile", "dependencies")]
        self.assertEqual(rebuild.check_recipe(install.ROOT, *args), lock)
        for field in range(len(args)):
            replacement = args.copy()
            replacement[field] = {}
            with self.assertRaises(ValueError):
                rebuild.check_recipe(install.ROOT, *replacement)

    def test_paper_lock_uses_only_installed_cli(self):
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


class ReplayTests(unittest.TestCase):
    def setUp(self):
        from tests.rebuild_offline import Walkthrough

        self.walk = Walkthrough()
        self.prefix = Path("/sample")
        self.folder = Path(self.enterContext(TemporaryDirectory())) / "replay"
        self.first = self.folder / "a/01"
        self.trace = b'11 execve("/sample/bin/lath", ["lath"], 0x1) = 0\n'

    def exercise(self, reply, error, invoke, trace=None):
        def launch(args, **kwargs):
            if trace is not None:
                Path(args[args.index("-o") + 1]).write_bytes(trace)
            if isinstance(reply, Exception):
                raise reply
            return reply

        self.walk.examples = invoke
        with patch("tools.rebuild.subprocess.run", side_effect=launch) as call:
            with self.assertRaises(error), rebuild.Records(self.folder) as records:
                self.walk.exercise(self.prefix, records, "a")
            call.assert_called_once()
        self.assertFalse(self.walk.base.exists())
        self.check_sums()

    def check_sums(self):
        sums = self.folder / "SHA256SUMS"
        paths = sorted((p for p in self.folder.rglob("*") if p.is_file() and p != sums), key=str)
        self.assertEqual(sums.read_text().splitlines(), [
            f"{install.digest(p)}  {p.relative_to(self.folder)}" for p in paths])

    def test_raw_records_for_both_installs(self):
        from contextlib import contextmanager, redirect_stdout
        import io

        @contextmanager
        def build(rev, label, records):
            proc = records.capture(f"{label}/install", ["/bin/cat"], cwd=self.prefix.parent,
                                   env={}, timeout=5, data=label.encode())
            proc.check_returncode()
            yield self.prefix, {"sourceCommit": rev}

        def check(prefix, records, label):
            self.assertEqual(prefix, self.prefix)
            proc = records.capture(f"{label}/01", ["/bin/cat"], cwd=prefix.parent,
                                   env={}, timeout=5, data=b"test")
            self.assertEqual(proc.stdout, b"test")

        with patch.object(rebuild, "rebuild", build), redirect_stdout(io.StringIO()), \
                patch.object(rebuild, "gettempdir", return_value=self.folder.parent):
            rebuild.run(self.folder, check)
        for label in ("a", "second-path"):
            self.assertEqual((self.folder / label / "install/stdout").read_bytes(), label.encode())
            self.assertEqual((self.folder / label / "01/stdout").read_bytes(), b"test")
            self.assertEqual(json.loads((self.folder / f"{label}.json").read_bytes()),
                             {"sourceCommit": rebuild.revision()})
        self.check_sums()

    def test_revocation_is_logged_and_stops_the_walkthrough(self):
        from contextlib import redirect_stderr
        import io

        failed = subprocess.CompletedProcess([], 3, b'{"error":{"code":"evidence.revoked"}}', b"")
        capture = io.StringIO()
        with redirect_stderr(capture):
            self.exercise(failed, AssertionError, lambda: self.walk.invoke("lint", "Main.lath", "--json"),
                          b"123 execve(trace) = 0\n")
        for field in ("lint", "evidence.revoked", "stdout SHA-256", "123 execve(trace)"):
            self.assertIn(field, capture.getvalue())
        self.assertEqual((self.first / "stdout").read_bytes(), failed.stdout)
        self.assertEqual(json.loads((self.first / "outcome.json").read_bytes()), {"returncode": 3})

    def test_zero_exit_with_network_trace(self):
        trace = self.trace + b"12 socket(AF_INET, SOCK_STREAM, 0) = 3\n"
        reply = subprocess.CompletedProcess([], 0, b"x" * 5000 + b"\xff", b"")
        self.exercise(reply, AssertionError, lambda: self.walk.invoke("serve", data=b"{}\n"), trace)
        for name, expected in {"stdin": b"{}\n", "stdout": reply.stdout,
                               "stderr": b"", "trace": trace}.items():
            self.assertEqual((self.first / name).read_bytes(), expected)
        request = json.loads((self.first / "request.json").read_bytes())
        self.assertEqual(request["argv"][-2:], ["/sample/bin/lath", "serve"])
        self.assertEqual(request["expectedExit"], 0)
        self.assertEqual(set(request["env"]), {"HOME", "PATH"})

    def test_malformed_response_after_clean_trace(self):
        reply = subprocess.CompletedProcess([], 0, b'{"missing":', b"")
        self.exercise(reply, json.JSONDecodeError, lambda: self.walk.cli("doctor"), self.trace)
        self.assertEqual((self.first / "stdout").read_bytes(), reply.stdout)
        self.assertEqual((self.first / "trace").read_bytes(), self.trace)

    def test_timeout_with_partial_bytes(self):
        error = subprocess.TimeoutExpired([], 1200, output=b"\xfe", stderr=b"\x00")
        self.exercise(error, subprocess.TimeoutExpired, lambda: self.walk.cli("lint"), self.trace)
        self.assertEqual((self.first / "stdout").read_bytes(), error.stdout)
        self.assertEqual((self.first / "stderr").read_bytes(), error.stderr)
        self.assertEqual((self.first / "trace").read_bytes(), self.trace)
        self.assertEqual(json.loads((self.first / "outcome.json").read_bytes()), {"timeout": True})

    def test_launch_error_without_trace(self):
        self.exercise(FileNotFoundError("missing strace"), FileNotFoundError,
                      lambda: self.walk.cli("lint"))
        self.assertIn("missing strace", (self.first / "outcome.json").read_text())
        self.assertFalse((self.first / "trace").exists())

    def test_no_trace_reuse_after_success(self):
        def launch(args, **kwargs):
            if args[-1] == "first":
                Path(args[args.index("-o") + 1]).write_bytes(self.trace)
            return subprocess.CompletedProcess([], 0, b"{}", b"")

        def examples():
            self.assertEqual(self.walk.invoke("first"), b"{}")
            self.walk.invoke("second")

        self.walk.examples = examples
        with patch("tools.rebuild.subprocess.run", side_effect=launch) as call:
            with self.assertRaises(FileNotFoundError), rebuild.Records(self.folder) as records:
                self.walk.exercise(self.prefix, records, "a")
            self.assertEqual(call.call_count, 2)
        self.assertTrue((self.first / "trace").is_file())
        self.assertFalse((self.folder / "a/02/trace").exists())
        self.assertTrue((self.folder / "a/02/stdout").is_file())
        self.check_sums()

    def test_changed_replay_cannot_finish(self):
        for case in ("altered", "deleted", "extra"):
            root = self.folder.with_name(case)
            with self.subTest(case=case), self.assertRaisesRegex(ValueError, "replay files"):
                with rebuild.Records(root) as records:
                    records.save("a.json", b"original")
                    if case == "deleted":
                        (root / "a.json").unlink()
                    else:
                        (root / ("a.json" if case == "altered" else "other")).write_bytes(b"new")
            with self.assertRaises(FileExistsError), rebuild.Records(root):
                self.fail("reused a previous directory")
