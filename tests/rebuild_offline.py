"""Exercise each isolated installation with the public tutorial and research workflows."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

from tests import qualification_ci as ci, qualification_service as service
from tests import qualification_toolchain as commands, qualification_typesetting as paper
from tests.qualification_distribution import launched
from tests.qualification_explicit import compare_declaration
from tests.qualification_modules import snapshot, unique
from tests.qualification_packages import diamond
from tools import rebuild


EXAMPLES = {
    "larger": ["larger"],
    "split_bound": ["split_bound"],
    "step_bound": ["step_bound"],
    "strict_bound": ["strict_bound"],
    "successor": ["bump", "bump_larger"],
    "semantic/clearly": ["larger"],
    "semantic/larger": ["larger"],
    "semantic/maps": ["embed", "reflect"],
    "semantic/methods": ["nextValue", "next_below_limit"],
    "semantic/reasoning": ["square", "expand_square", "ordered", "increase", "binomial"],
}


def article_receipt(build, reply):
    """Check the v2 input capture and the linked D02 receipt separately."""
    report = reply["result"]
    original = {field: build[field] for field in (
        "version", "manifestSha256", "lockSha256", "settings", "settingsSha256",
        "environmentSha256", "revisions", "inputs",
    )}
    expected = service.digest(commands.canonical(dict(original, mode="project")))
    if (reply["snapshot"] != expected or report["snapshot"] != expected
            or reply["revisions"] != build["revisions"]):
        raise ValueError("Changed article input")
    if (report["paperSnapshot"] != build["snapshot"]
            or report["lockSha256"] != build["lockSha256"]):
        raise ValueError("Changed article linkage")
    if report["texSha256"] != service.digest(report["tex"]):
        raise ValueError("Changed generated TeX")
    # D02 sees the pre-CLI result, whose snapshot describes the linked paper.
    return dict(report, snapshot=report["paperSnapshot"])


class Walkthrough(unittest.TestCase):
    def exercise(self, prefix, records, label):
        with TemporaryDirectory() as temp:
            self.base = Path(temp)
            self.prefix = prefix
            self.records = records
            self.label = label
            self.sequence = 0
            self.home = self.base / "home"
            self.home.mkdir()
            self.work = self.base / "work"
            self.work.mkdir()
            self.examples()
            self.tutorial()
            self.exchange()
            self.trial()
            self.packages()
            self.article()
            self.assertEqual(list(self.home.iterdir()), [])

    def invoke(self, *args, data=b"", status=0, write=False):
        before = snapshot(self.work)
        self.sequence += 1
        name = f"{self.label}/{self.sequence:02}"
        trace = self.base / f"calls-{self.sequence}"
        cmd = [shutil.which("strace"), "--seccomp-bpf", "-qq", "-f", "-s", "4096", "-o", trace,
               "-e", "trace=%network,execve,execveat", self.prefix / "bin/lath", *args]
        proc = self.records.capture(name, cmd, cwd=self.work, data=data, expected=status,
                                    trace=trace, timeout=1200,
                                    env={"HOME": str(self.home), "PATH": str(self.prefix / "bin")})
        calls = (self.records.root / name / "trace").read_text()
        if proc.returncode != status or proc.stderr:
            print("Offline install unexpected process result", args, proc.returncode,
                  "stdout SHA-256", sha256(proc.stdout).hexdigest(),
                  "stderr SHA-256", sha256(proc.stderr).hexdigest(), file=sys.stderr)
            print("Offline install trace", calls, file=sys.stderr)
            print("Offline install stdout prefix", proc.stdout[:4096], file=sys.stderr)
        self.assertEqual((proc.returncode, proc.stderr), (status, b""), (args, proc.stdout[:250]))
        processes = launched(calls)
        host, backend = self.prefix / "bin/lath", self.prefix / "lib/lath/bin/lean"
        self.assertTrue(processes, "Missing traced host invocation")
        self.assertEqual(processes[0], host)
        self.assertTrue(all(p == backend for p in processes[1:]))
        if not write:
            self.assertEqual(snapshot(self.work), before)
        return proc.stdout

    def cli(self, cmd, *args, status=0, write=False):
        output = self.invoke(cmd, *args, "--json", status=status, write=write)
        reply = json.loads(output, object_pairs_hook=unique)
        commands.ToolchainTests().envelope(reply, cmd, status)
        print("Offline install CLI", cmd, status, reply["snapshot"], flush=True)
        return reply

    def examples(self):
        files = {str(p.relative_to(service.EXAMPLES).with_suffix("")): p
                 for p in service.EXAMPLES.rglob("*.lath")}
        self.assertEqual(set(files), set(EXAMPLES))
        requests = []
        for i, name in enumerate(EXAMPLES):
            params = {"source": files[name].read_bytes().decode(), "unit": files[name].name}
            requests.append(service.frame("verify", params, identifier=i))
        data = "".join(map(service.encode, requests)).encode()
        output = self.invoke("serve", "--protocol", "2", data=data)
        for packet, req, names in zip(output.splitlines(), requests, EXAMPLES.values(), strict=True):
            row = json.loads(packet, object_pairs_hook=unique)
            self.assertEqual((row["id"], row["command"], row["exitCode"]),
                             (req["id"], "verify", 0), row["diagnostics"][:1])
            params = req["params"]
            self.assertEqual(row["revisions"], {params["unit"]: service.digest(params["source"])})
            service.ServiceTests().envelope(row)
            digest = commands.ToolchainTests().checked(row["result"], names)
            print("Offline install example", req["id"], *names, digest, flush=True)

    def tutorial(self):
        source = self.work / "Main.lath"
        text = (rebuild.ROOT / "docs/installation.md").read_text().split("```text\n", 1)[1].split("```", 1)[0]
        self.assertEqual(text, commands.CLEAN)
        source.write_text(text)
        self.assertEqual(self.cli("doctor")["result"]["state"], "ready")
        ids = set()
        for op in ("check", "lint", "test", "audit", "verify", "ci"):
            row = self.cli(op, source)
            self.assertEqual(row["revisions"], {source.name: service.digest(text)})
            self.assertIs(row["result"]["verified"], op == "verify")
            if op == "ci":
                ci.CiTests().report(row, 0)
            if op == "verify":
                commands.ToolchainTests().checked(row["result"], ["selfEqual"])
            ids.add(row["snapshot"])
        self.assertEqual(len(ids), 1)
        source.write_text(commands.OPEN)
        for op in ("verify", "ci"):
            row = self.cli(op, source, status=1)
            self.assertIn("proof.hole", [d["code"] for d in row["diagnostics"]])
        source.write_text(text)
        study = self.work / "Study"
        study.mkdir()
        (study / source.name).write_text(text)
        self.cli("init", study, "--name", "Study", write=True)
        self.assertEqual(self.cli("build", study)["result"]["order"], ["Study.Main"])
        ci.CiTests().report(self.cli("ci", study), 0)

    def exchange(self):
        claims = []
        for cmd, language in (("import", "lean"), ("export", "lath"), ("roundtrip", "lath")):
            path = self.work / ("larger." + language)
            shutil.copyfile(service.EXAMPLES / path.name, path)
            row = self.cli(cmd, path)
            claim = commands.ToolchainTests().converted(row["result"], language,
                                                       path.read_text(), "larger")
            claims.append(claim)
        for claim in claims[1:]:
            compare_declaration(self, claims[0], claim)

    def trial(self):
        path = self.work / "Draft.lath"
        path.write_text(service.MISTAKE.replace("  calculation\n", "  calc\n"))
        self.assertEqual(service.digest(path.read_text()), service.BAD_REVISION)
        args = (path, "strict_bound", "s1", service.FIX, "--revision")
        row = self.cli("try", *args, service.BAD_REVISION)
        service.ServiceTests().envelope(row)
        self.assertIs(row["result"]["verified"], True)
        self.assertIs(row["result"]["applied"], False)
        self.assertIs(row["result"]["after"]["statementPreserved"], True)
        self.assertEqual(row["result"]["source"], service.BOUND.replace("  calculation\n", "  calc\n"))
        conflict = self.cli("try", *args, "0" * 64, status=2)
        self.assertEqual(conflict["error"]["code"], "edit.conflict")

    def packages(self):
        study = self.work / "Diamond"
        for name, data in diamond().items():
            path = study / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data if isinstance(data, bytes) else data.encode())
        self.cli("build", study, "--lock", write=True)
        row = self.cli("ci", study)
        ci.CiTests().report(row, 0)
        self.assertEqual(len(row["revisions"]), 5)
        self.assertEqual(len(row["result"]["stages"][0]["evidence"]["modules"]), 4)

    def article(self):
        # Keep D02's independent paper checks, replacing only its transport.
        # Neither the development probe nor its checkout may supply the lock.
        class InstalledPaper(paper.TypesettingTests):
            def run_probe(inner, mode):
                if mode == "lock":
                    return self.cli("build", inner.root, "--lock", write=True)["result"]
                self.assertEqual(mode, "render")
                return article_receipt(inner.build, self.cli("doc", inner.root))

        oracle = InstalledPaper()
        try:
            oracle.root = self.work / "Article"
            oracle.root.mkdir()
            oracle.test_checked_paper()
        finally:
            self.assertTrue(oracle.doCleanups())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    rebuild.run(parser.parse_args().output, Walkthrough().exercise)
