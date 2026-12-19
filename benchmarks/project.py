"""Section C public full-project checks on the installed CLI."""

import argparse
from dataclasses import asdict
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from benchmarks import cold, project_evidence as evidence, public_project
from benchmarks.performance import PLAN, Observation
from lath.backend import LeanWorker
from tests.qualification_modules import snapshot, unique
from tests.qualification_packages import canonical, identity
from tests.qualification_toolchain import ToolchainTests
from tools.install import digest


ENVIRONMENT = "b3a9d54ea6473d3ec93680a6c6cf569a7ad81d3416ba88a7e0773c2784bc882f"


def check_lock(root, files, linked):
    if linked["diagnostics"] != [] or linked["revision"] != linked["snapshot"]:
        raise ValueError("Unexpected build diagnostics or revision")
    check_environment_lock(root, files, linked, ENVIRONMENT)


def check_environment_lock(root, files, linked, expected_environment):
    lock = linked["lock"]
    environment = lock["environment"]
    if (evidence.digest(environment) != expected_environment
            or linked["environmentSha256"] != expected_environment
            or linked["verified"] is not False or linked["complete"] is not True
            or linked["proofState"] != "unchecked"):
        raise ValueError("Unrecognized link receipt")
    packages = []
    if "vendor/Left/lath.toml" in files:
        for paths, unit in ((["vendor/Left/vendor/Base", "vendor/Right/vendor/Base"], "M00"),
                            (["vendor/Left"], "M01"), (["vendor/Right"], "M02")):
            owner = root / paths[0]
            resources = {p: digest(owner / p) for p in (unit + ".lath", "lath.lock")}
            for other in paths[1:]:
                if (identity(root / other) != identity(owner)
                        or any(digest(root / other / p) != value for p, value in resources.items())):
                    raise ValueError("Inconsistent diamond dependency")
            packages.append(dict(identity(owner), paths=paths, files=resources))
    expected = dict(version=1, root=identity(root), environment=environment, packages=packages)
    path = root / "lath.lock"
    if (lock != expected or path.read_bytes() != canonical(expected) + b"\n"
            or linked["lockSha256"] != digest(path)
            or linked["settingsSha256"] != expected["root"]["settingsSha256"]
            or linked["manifestSha256"] != expected["root"]["manifestSha256"]
            or linked["revisions"] != {n: evidence.digest(v) for n, v in files.items()
                                       if n.endswith(".lath")}):
        raise ValueError("Changed package identity or lock")


def prepare(host, root, files, order, output):
    root.mkdir()
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(text.encode())
    for i, rel in enumerate(order):
        target = root / rel
        proc = subprocess.run([host, "build", target, "--lock", "--json"], cwd=target,
                              env={"PATH": str(host.parent)}, stdin=subprocess.DEVNULL,
                              capture_output=True, timeout=600)
        (output / f"lock-{i}.json").write_bytes(proc.stdout)
        (output / f"lock-{i}.stderr").write_bytes(proc.stderr)
        if proc.returncode or proc.stderr:
            raise ValueError("Failed to prepare project inputs")
        frame = json.loads(proc.stdout, object_pairs_hook=unique)
        ToolchainTests().envelope(frame, "build", 0)
        if frame["diagnostics"] or frame["error"] is not None or frame["result"]["verified"] is not False:
            raise ValueError("Unexpected lock result")
        if rel == ".":
            linked = frame["result"]
    locks = {(root / rel / "lath.lock").relative_to(root).as_posix() for rel in order}
    inventory = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
    if (inventory != set(files) | locks
            or any((root / name).read_bytes() != text.encode() for name, text in files.items())):
        raise ValueError("Setup changed the public project")
    check_lock(root, files, linked)
    return linked


def series(host, parent, output, job, root, inputs):
    files, modules, rows, originals, linked = inputs
    before = snapshot(root)
    observations = []
    expected = None
    sessions = set()
    with (output / "samples.jsonl").open("x") as log:
        for index in range(job.samples):
            row = dict(index=index, checked=False)
            try:
                if snapshot(root) != before:
                    raise ValueError("Changed project before cold launch")
                raw = output / f"{index:02}.json"
                with cold.fresh_leaf(parent, index) as group:
                    cold.capture(host, root, group, raw, row, [host, "verify", root, "--json"])
                result = evidence.validate(raw, files, modules, rows, originals, linked)
                worker = result.pop("lastWorkerId")
                if worker in sessions:
                    raise ValueError("Replayed project process")
                sessions.add(worker)
                row["lastWorkerId"] = worker
                if ((index and result != expected) or snapshot(root) != before
                        or row["wallNs"] <= 0):
                    raise ValueError("Inconsistent cold project verification")
                expected = result
                row.update(result)
                observation = Observation(job.name, index, (row["wallNs"],),
                                          row["memory"]["peakBytes"], True)
                row.update(asdict(observation))
                observations.append(observation)
            except BaseException as error:
                row["failure"] = f"{type(error).__name__}: {error}"
                raise
            finally:
                print(json.dumps(row, sort_keys=True), file=log, flush=True)
    return observations


def run(prefix, parent, output):
    job = next(job for job in PLAN if job.name == "project")
    host, pin, installed, commit = cold.prepare(prefix, parent, output, job.name)
    files, modules = evidence.pinned(), evidence.order()
    rows = evidence.catalog(files, modules)
    if len(rows) != 1000 or len(modules) != 50:
        raise ValueError("Incomplete full-project input")
    with TemporaryDirectory() as temp:
        root = Path(temp) / "Study"
        linked = prepare(host, root, files, public_project.LOCK_ORDER, output)
        with LeanWorker(timeout=600) as worker:
            originals = evidence.independent(worker, rows, output)
        observations = series(host, parent, output, job, root, (files, modules, rows, originals, linked))
    if (digest(host) != pin or cold.clean_revision() != commit
            or cold.inventory(host.parent.parent) != installed):
        raise ValueError("Changed project inputs")
    cold.finish(output, observations, job.name)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        run(args.prefix, args.delegation, args.output)
    except (ValueError, OSError, subprocess.SubprocessError, AssertionError) as failure:
        raise SystemExit(str(failure))
    print("Public project observations collected")
