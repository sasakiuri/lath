"""Public section C linked edits with fresh serial verification for every input."""

import argparse
from dataclasses import asdict
import json
import os
from pathlib import Path
import select
import subprocess
from tempfile import TemporaryDirectory
import time

from benchmarks import cold, linked_build, linked_evidence as audit
from benchmarks import project_evidence as evidence, public_project, resident
from benchmarks.performance import GIB, PLAN, Observation
from lath.backend import LeanWorker
from tests.qualification_modules import snapshot, unique
from tools.install import digest


def environment(prefix):
    return {"PATH": str(prefix.resolve(strict=True) / "lib/lath/bin")}


def prepare(executable, env, root, files, order, output, pins):
    root.mkdir()
    for name, contents in files.items():
        target = root / name
        target.parent.mkdir(exist_ok=True, parents=True)
        with target.open("xb") as file:
            file.write(contents.encode())
    for n, rel in enumerate(order):
        path = output / f"lock-{n}.json"
        with path.open("xb") as out, path.with_suffix(".stderr").open("xb") as err:
            proc = subprocess.run([executable, "lock", root / rel], cwd=root, env=env,
                                  stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=600)
        if proc.returncode or path.with_suffix(".stderr").stat().st_size:
            raise ValueError("Lock setup failed")
        if rel == ".":
            linked = json.loads(path.read_bytes(), object_pairs_hook=unique)
    locks = {(root / rel / "lath.lock").relative_to(root).as_posix() for rel in order}
    if ({p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} != set(files) | locks
            or any((root / name).read_bytes() != text.encode() for name, text in files.items())):
        raise ValueError("Changed locked project input")
    audit.check_lock(root, files, linked, *pins)
    return snapshot(root)


def update(root, before, files, path, contents):
    target = root / path
    if snapshot(root) != before or files[path] == contents or not path.endswith(".lath"):
        raise ValueError("Wrong initial project or ineffective edit")
    target.write_bytes(contents.encode())
    after = snapshot(root)
    if ({p for p in before.keys() | after.keys() if before.get(p) != after.get(p)} != {target}
            or after[target][-1] != contents.encode()):
        raise ValueError("Edit affected other files")
    files[path] = contents
    return after


def receive(proc, n, count, path):
    packet = f"{n}\n".encode()
    start = time.monotonic_ns()
    events = select.poll()
    events.register(proc.stdout, select.POLLIN)
    if os.write(proc.stdin.fileno(), packet) != len(packet):
        raise ValueError("Short edit request")
    lines = 0
    with path.open("xb") as out:
        while lines < count + 2:
            remaining = 600_000_000_000 - (time.monotonic_ns() - start)
            if remaining <= 0 or not events.poll((remaining + 999_999) // 1_000_000):
                raise subprocess.TimeoutExpired(proc.args, 600)
            block = os.read(proc.stdout.fileno(), 65536)
            if not block:
                raise ValueError("Truncated project response")
            out.write(block)
            lines += block.count(b"\n")
            if out.tell() > 8 * GIB:
                raise ValueError("Excessive project response")
    if lines != count + 2 or not block.endswith(b"\n"):
        raise ValueError("Extra project response")
    return time.monotonic_ns() - start


def serial(executable, env, root, path, **placement):
    with path.open("xb") as out, path.with_suffix(".stderr").open("xb") as err:
        proc = subprocess.run([executable, "serial", root], input=b"0\n", cwd=root,
                              stdout=out, stderr=err, env=env, timeout=600, **placement)
    if proc.returncode or path.with_suffix(".stderr").stat().st_size:
        raise ValueError("Fresh verification failed")


def inputs(job, output):
    files, modules = evidence.pinned(), evidence.order()
    target = 19 if job.name == "leaf" else 10
    affected = {f"M{i:02}.lath" for i in range(target, 20)}
    catalogs = {}
    with LeanWorker(timeout=600) as worker:
        for changed in (False, True):
            name, edit = public_project.edit(job.name, int(not changed))
            rows = evidence.catalog({**files, name: edit}, modules, changed=target if changed else None)
            if len(rows) != 1000 or len(modules) != 50:
                raise ValueError("Missing public edit input")
            folder = output / ("alternate" if changed else "original")
            folder.mkdir()
            catalogs[changed] = (rows, evidence.independent(worker, rows, folder))
    return files, modules, affected, catalogs


def series(proc, group, job, output, *, executable, env, root, parent, pins, fixture, before):
    files, modules, affected, catalogs = fixture
    observations, sessions = [], set()
    previous = None
    with (output / "samples.jsonl").open("x") as log:
        for index in range(-1, job.samples):
            n = index + 1
            row = dict(index=index, checked=False, warmup=n == 0)
            raw, fresh = output / f"{n:03}.jsonl", output / f"{n:03}-serial.jsonl"
            try:
                if n:
                    path, edit = public_project.edit(job.name, index)
                    before = update(root, before, files, path, edit)
                    row.update(path=path, revision=evidence.digest(edit))
                rows, originals = catalogs[bool(n % 2)]
                if snapshot(root) != before:
                    raise ValueError("Changed project before measurement")
                with resident.peak_window(group, row):
                    row["enclosingNs"] = receive(proc, n, len(rows), raw)
                row["responseSha256"] = digest(raw)
                if snapshot(root) != before or proc.poll() is not None:
                    raise ValueError("Changed project or lost worker")
                current = audit.check(raw, "resident", n, rows, modules, originals, affected, previous)
                audit.check_lock(root, files, current.linked, *pins)
                if current.elapsed > row["enclosingNs"]:
                    raise ValueError("Impossible verification clock")
                with cold.fresh_leaf(parent, n + 1) as control:
                    with cold.child_placement(control) as placement:
                        serial(executable, env, root, fresh, **placement)
                    row["serialMemory"] = cold.memory(control)
                row["serialSha256"] = digest(fresh)
                clean = audit.check(fresh, "serial", 0, rows, modules, originals, set())
                audit.compare(current, clean)
                if (clean.last in sessions or snapshot(root) != before
                        or row["serialMemory"]["peakBytes"] > job.peak_gib * GIB):
                    raise ValueError("Unclean comparison or excessive memory")
                sessions.add(clean.last)
                previous = current
                row.update(snapshot=current.linked["snapshot"], evidence=current.semantic,
                           lastWorkerId=current.last, serialWorkerId=clean.last,
                           verificationNs=current.elapsed, checked=True)
                if n:
                    sample = Observation(job.name, index, (current.elapsed,), row["peakBytes"], True)
                    observations.append(sample)
                    row.update(asdict(sample))
            except BaseException as error:
                row["failure"] = f"{type(error).__name__}: {error}"
                raise
            finally:
                print(json.dumps(row, sort_keys=True), file=log, flush=True)
    return observations


def run(prefix, parent, output, workload):
    if workload not in ("leaf", "dependency"):
        raise ValueError("Unknown edit series")
    job = next(j for j in PLAN if j.name == workload)
    host, pin, installed, commit = cold.prepare(prefix, parent, output, workload)
    fixture = inputs(job, output)
    with TemporaryDirectory() as temp:
        root = Path(temp) / "Study"
        executable, metadata = linked_build.build(Path(temp) / "source", commit, prefix)
        (output / "instrumentation.json").write_text(json.dumps(metadata, sort_keys=True) + "\n")
        env, pins = environment(prefix), (pin, metadata["binarySha256"])
        before = prepare(executable, env, root, fixture[0], public_project.LOCK_ORDER, output, pins)

        def collect(proc, group, job, output):
            return series(proc, group, job, output, executable=executable, env=env, root=root,
                          parent=parent, pins=pins, fixture=fixture, before=before)

        observations = resident.capture([executable, "resident", root], env["PATH"], parent,
                                        output, job, collect, env=env)
        if digest(executable) != metadata["binarySha256"]:
            raise ValueError("Changed project client")
    if (digest(host) != pin or cold.clean_revision() != commit
            or cold.inventory(host.parent.parent) != installed):
        raise ValueError("Changed measurement inputs")
    cold.finish(output, observations, workload)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workload", choices=("leaf", "dependency"), required=True)
    args = parser.parse_args()
    try:
        run(args.prefix, args.delegation, args.output, args.workload)
    except (ValueError, OSError, subprocess.SubprocessError, AssertionError) as failure:
        raise SystemExit(str(failure))
    print("Public", args.workload, "observations collected")
