"""Unscored live linked controls. Never substitute these for the 50-module series."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from benchmarks import cold, linked, linked_build, linked_evidence as audit
from benchmarks import project_evidence as evidence, public_project
from lath.backend import LeanWorker
from tests.qualification_modules import snapshot
from tools.install import digest
from tools.specification import parse


MODULES = [(f"Study.M{i}", f"M{i}.lath") for i in range(4)]
PARENTS = (None, 0, 1, 0)


def manuscript(i, alternate=False):
    parent = PARENTS[i]
    reason = ("  take n\n  by reflexivity" if parent is None or alternate
              else f"  by M{parent}.natural{parent}")
    prefix = "" if parent is None else f"import M{parent}\n"
    return prefix + f"lemma natural{i}\n  show ∀ n : ℕ, n = n\nproof\n{reason}\nend\n"


def catalog(files, changed):
    rows = []
    for i, (module, path) in enumerate(MODULES):
        parent = None if i in changed else PARENTS[i]
        name, lean = f"natural{i}", f"LathPaper0XDecl{i}"
        text = files[path]
        item, = [c for c in parse(text).children if c.kind == "item"]
        piece = text.encode()[item.start:item.end].decode().replace("lemma " + name, "lemma " + lean)
        direct = closure = ()
        proof = "fun k => (rfl : k = k)"
        if parent is not None:
            direct, closure = (parent,), (*rows[parent].closure, parent)
            proof = rows[parent].lean_name
            piece = piece.replace(f"by M{parent}.natural{parent}", "by " + proof)
        rows.append(evidence.Claim(name, module + "." + name, path, evidence.digest(text),
                                   (item.start, item.end), piece, lean,
                                   f"theorem {lean} : ∀ k : ℕ, k = k := {proof}", direct, closure))
    return rows


def fixture(output):
    files = {"lath.toml": public_project.manifest("Study", ())}
    files.update({path: manuscript(i) for i, (_, path) in enumerate(MODULES)})
    cases = []
    with LeanWorker(timeout=600) as worker:
        for n, changed in enumerate((set(), {3}, {3, 1})):
            folder = output / f"original-{n}"
            folder.mkdir()
            rows = catalog({**files, **{f"M{i}.lath": manuscript(i, True) for i in changed}}, changed)
            cases.append((rows, evidence.independent(worker, rows, folder)))
    return files, cases


def exercise(executable, env, root, output, pins):
    files, cases = fixture(output)
    before = linked.prepare(executable, env, root, files, (".",), output, pins)
    previous = None
    seen = set()
    with (output / "resident.stderr").open("xb") as errors, subprocess.Popen(
            [executable, "resident", root], cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            env=env, stderr=errors) as proc:
        try:
            for n, (rows, originals) in enumerate(cases):
                affected = (set(), {"M3.lath"}, {"M1.lath", "M2.lath"})[n]
                if n:
                    target = 3 if n == 1 else 1
                    before = linked.update(root, before, files, f"M{target}.lath", manuscript(target, True))
                raw = output / f"resident-{n}.jsonl"
                elapsed = linked.receive(proc, n, len(rows), raw)
                current = audit.check(raw, "resident", n, rows, MODULES, originals, affected, previous)
                audit.check_lock(root, files, current.linked, *pins)
                if current.elapsed > elapsed or snapshot(root) != before:
                    raise ValueError("Bad clock or changed project")
                print("Resident", n, current.linked["snapshot"], digest(raw), flush=True)
                fresh = output / f"serial-{n}.jsonl"
                linked.serial(executable, env, root, fresh)
                clean = audit.check(fresh, "serial", 0, rows, MODULES, originals, set())
                audit.compare(current, clean)
                if clean.last in seen or snapshot(root) != before:
                    raise ValueError("Repeated comparison or changed project")
                print("Matched fresh serial", n, current.semantic, digest(fresh), flush=True)
                seen.add(clean.last)
                previous = current
            # A false replacement invalidates the proof even with a warm cache.
            bad = manuscript(0).replace("n = n", "n = 0")
            before = linked.update(root, before, files, "M0.lath", bad)
            proc.stdin.write(b"3\n")
            proc.stdin.close()
            proc.wait(timeout=600)
            if proc.returncode != 1 or proc.stdout.read(1) or snapshot(root) != before:
                raise ValueError("Accepted false claim, partial output or abnormal exit")
        finally:
            if proc.poll() is None:
                proc.kill()
    error = (output / "resident.stderr").read_text()
    if not error.startswith('Error: "incremental.claim: Study.M0.natural0 '):
        raise ValueError("Unexpected rejection reason")
    print("Rejected changed goal without partial publication")
    (root / "M0.lath").write_text(manuscript(0))
    with (root / "lath.lock").open("ab") as file:
        file.write(b" ")
    before = snapshot(root)
    changed = subprocess.run([executable, "serial", root], cwd=root, env=env,
                             input=b"0\n", capture_output=True, timeout=600)
    (output / "stale.stderr").write_bytes(changed.stderr)
    if (changed.returncode != 1 or changed.stdout or snapshot(root) != before
            or b"package.lock" not in changed.stderr):
        raise ValueError("Expected a stale lock error")
    print("Rejected stale lock without publication")


def run(prefix, output):
    output.mkdir()
    installed = cold.inventory(prefix)
    pin = json.loads((cold.ROOT / "docs/release/linux-build.json").read_bytes())["artifacts"]
    if any(installed[k]["sha256"] != v for k, v in pin.items()):
        raise ValueError("Unpinned installation")
    commit = cold.clean_revision()
    print("Linked controls", commit, flush=True)
    with TemporaryDirectory() as temp:
        executable, meta = linked_build.build(Path(temp) / "source", commit, prefix, controls=True)
        print(json.dumps(meta, sort_keys=True), flush=True)
        env, pins = linked.environment(prefix), (pin["bin/lath"], meta["binarySha256"])
        exercise(executable, env, Path(temp) / "Study", output, pins)
        if digest(executable) != meta["binarySha256"]:
            raise ValueError("Changed probe")
    if installed != cold.inventory(prefix) or cold.clean_revision() != commit:
        raise ValueError("Changed installed compiler or revision")
    print("Four-module functional control only. No incremental score.")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve())
