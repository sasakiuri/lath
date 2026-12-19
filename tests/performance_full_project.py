"""Check the full public locks and originals plus an unscored 40-claim live control."""

from copy import deepcopy
from hashlib import sha256
import json
import mmap
from pathlib import Path
import subprocess
import sys

from benchmarks import cold, project, project_evidence as evidence, public_project
from lath.backend import LeanWorker
from tests.qualification_modules import snapshot
from tests.qualification_toolchain import ToolchainTests
from tools.install import digest


def mutations(path, rows, originals):
    # Exercise a projected declaration that relies on a proof from M00.
    target = 22
    with path.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as raw:
        claims = {}
        def keep(key, row):
            if key == rows[target].identifier:
                claims[key] = row

        evidence.read_parts(raw, [r.identifier for r in rows], keep)
    original = claims[rows[target].identifier]
    for key in ("verified", "revision", "span", "premise", "closure", "id", "body", "axiom"):
        bad = deepcopy(original)
        prior = -1
        if key == "verified":
            bad["verified"] = False
        elif key == "revision":
            bad["revision"] = "0" * 64
        elif key == "span":
            bad["projection"]["origins"][0]["source"][1] -= 1
        elif key == "premise":
            bad["dependencies"] = []
        elif key == "closure":
            bad["closure"] = []
        elif key == "id":
            prior = bad["proof"]["first"]["request"]["id"]
        elif key == "body":
            body = bad["proof"]["second"]["result"]["declarations"][-1]["bodyExpr"]
            body["root"] = len(body["nodes"])
        else:
            bad["proof"]["first"]["result"]["unapproved"][rows[target].lean_name] = ["False"]
        try:
            evidence.check_claim(ToolchainTests(), rows, target, bad, originals, prior)
        except (AssertionError, ValueError):
            continue
        raise ValueError(f"Accepted altered project {key}")
    print("Refused eight altered dependency proofs", flush=True)


def exercise(prefix, output):
    output.mkdir()
    commit = cold.clean_revision()
    installed = cold.inventory(prefix)
    pins = json.loads((cold.ROOT / "docs/release/linux-build.json").read_bytes())["artifacts"]
    if any(installed[k]["sha256"] != v for k, v in pins.items()):
        raise ValueError("Unpinned installation")
    host = prefix / "bin/lath"
    print("Public project control", commit, flush=True)
    sample = {"lath.toml": public_project.manifest("Study", ()),
              "M00.lath": public_project.manuscript(0),
              "M01.lath": public_project.manuscript(1).replace("Base.M00", "M00")}
    modules = [("Study.M00", "M00.lath"), ("Study.M01", "M01.lath")]
    for full in (False, True):
        folder = output / ("complete" if full else "two")
        folder.mkdir()
        files = evidence.pinned() if full else sample
        order = evidence.order() if full else modules
        rows = evidence.catalog(files, order)
        root = folder / "Study"
        linked = project.prepare(host, root, files, public_project.LOCK_ORDER if full else (".",), folder)
        if ([(m["name"], m["path"]) for m in linked["modules"]] != order
                or linked["order"] != [name for name, _ in order]
                or [d["id"] for m in linked["modules"] for d in m["declarations"]]
                != [r.identifier for r in rows]):
            raise ValueError("Changed public graph")
        print("Linked", len(rows), linked["snapshot"], "verified", linked["verified"], flush=True)
        with LeanWorker(timeout=600) as worker:
            originals = evidence.independent(worker, rows, folder)
        print("Direct Lean", len(originals), sha256(json.dumps(originals, sort_keys=True).encode()).hexdigest(),
              flush=True)
        if full:
            continue
        before = snapshot(root)
        raw = folder / "verify.json"
        with raw.open("xb") as out, (folder / "verify.stderr").open("xb") as err:
            proc = subprocess.run([host, "verify", root, "--json"], env={"PATH": str(host.parent)},
                                  cwd=root, stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=1200)
        if proc.returncode or (folder / "verify.stderr").stat().st_size or snapshot(root) != before:
            raise ValueError("Live control failed or modified a file")
        checked = evidence.validate(raw, files, order, rows, originals, linked)
        print("Verified", json.dumps(checked, sort_keys=True), "raw SHA-256", digest(raw), flush=True)
        mutations(raw, rows, originals)
    if cold.inventory(prefix) != installed or cold.clean_revision() != commit:
        raise ValueError("Changed installation or development revision")
    print("Verified the two-module control only. No full project timing or score.")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve())
