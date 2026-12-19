"""Run the thirteen public section C workloads once in order on an approved runner."""

import argparse
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from benchmarks import accounting, batch, cold, linked, project, resident, semantic, translation
from benchmarks.performance import GIB, PLAN, positive, summarize, summarize_workload
from tests.qualification_modules import unique
from tools.install import digest


COLD = {"cold", "worker", "project"}
BATCH = {"parse", "compile", "local"}


def dispatch(name, prefix, parent, output):
    if name in ("cold", "worker"):
        return cold.run(prefix, parent, output, name)
    if name in ("warm", "edit"):
        return resident.run(prefix, parent, output, name)
    if name in BATCH:
        return batch.run(parent, output, name)
    if name == "semantic":
        return semantic.run(prefix, parent, output)
    if name in ("forward", "reverse"):
        return translation.run(prefix, parent, output, name)
    if name == "project":
        return project.run(prefix, parent, output)
    if name in ("leaf", "dependency"):
        return linked.run(prefix, parent, output, name)
    raise ValueError("Unrecognized workload")


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def save(path, data):
    with path.open("x") as stream:
        print(canonical(data), file=stream)


def trace(name, index, row):
    if name in COLD:
        suffix = "jsonl" if name == "worker" else "json"
        return {f"{index:02}.{suffix}": row["stdoutSha256"],
                f"{index:02}.stderr": row["stderrSha256"]}
    if name in ("warm", "edit", "semantic"):
        label = "warmup" if index == -1 else f"{index:03}"
        if name == "semantic":
            label = "capabilities" if index == -2 else f"{index+1:03}"
        return {f"{label}.request": row["requestSha256"], f"{label}.json": row["responseSha256"]}
    if name in ("leaf", "dependency"):
        return {f"{index+1:03}.jsonl": row["responseSha256"],
                f"{index+1:03}-serial.jsonl": row["serialSha256"]}
    return {f"{index+1:03}.json": row["rawSha256"]}


def supporting(job):
    """Files separate from the primary per-sample transcript hashes."""
    name = job.name
    paths = {"samples.jsonl", "environment.json", "probe.json", f"{name}-summary.json"}
    if name not in COLD:
        paths.update(("exit.json", "lifetime.json"))
    if name == "worker":
        paths.update(f"{i:02}.requests" for i in range(job.samples))
    if name in BATCH:
        paths.add("queries.json" if name == "local" else batch.UNIT)
    if name in ("forward", "reverse"):
        paths.update(("instrumentation.json", "original.request", "original.json", "original.stderr"))
    if name in ("project", "leaf", "dependency"):
        paths.update(f"lock-{i}.{ext}" for i in range(5) for ext in ("json", "stderr"))
        if name != "project":
            paths.add("instrumentation.json")
            paths.update(f"{i:03}-serial.stderr" for i in range(job.samples + 1))
        for base in (("",) if name == "project" else ("original/", "alternate/")):
            paths.update(f"{base}reference-{i:02}.{ext}" for i in range(10) for ext in ("lean", "json"))
    return paths


def supporting_hashes(job, folder):
    files = {}
    for name in sorted(supporting(job)):
        path = folder / name
        if (path.is_symlink() or not path.is_file() or path.stat().st_nlink != 1
                or (path.stat().st_size == 0) != name.endswith(".stderr")):
            raise ValueError(f"Missing or invalid control record {job.name}/{name}")
        files[name] = digest(path)
    return files


def clocks(name):
    if name in BATCH:
        return ("elapsedNs",)
    if name in ("forward", "reverse"):
        return ("conversionNs",)
    if name in ("leaf", "dependency"):
        return ("verificationNs",)
    if name == "semantic":
        return ("searchNs",)
    if name == "worker":
        return ("handshakeNs", "firstNs")
    return ("wallNs",)


def confirm(job, observations, folder, commit, profile):
    """Cross-check live observations with the raw log. Never import a verdict."""
    name = job.name
    expected, breaches = summarize_workload(name, observations)
    if breaches:
        raise ValueError(f"Over budget {name}: {breaches}")
    report = dict(workload=name, metrics=expected, breaches=[])
    if canonical(read(folder / f"{name}-summary.json")) != canonical(report):
        raise ValueError("Series summary differs from live observations")
    environment = read(folder / "environment.json")
    if (environment["commit"] != commit or environment["workload"] != name
            or canonical(read(folder / "probe.json")) != canonical(profile)):
        raise ValueError("Changed measurement environment")
    rows = [json.loads(line, object_pairs_hook=unique)
            for line in (folder / "samples.jsonl").read_bytes().splitlines()]
    extra = 0 if name in COLD else (2 if name == "semantic" else 1)
    if len(rows) != extra + job.samples:
        raise ValueError("Wrong raw sample count")
    expected_files = {}
    for position, row in enumerate(rows):
        index = position - extra
        if row["checked"] is not True or "failure" in row:
            raise ValueError("Missing check or failed sample")
        if extra:
            if row["warmup"] is not (index == -1):
                raise ValueError("Invalid warmup")
            if name in ("warm", "edit", "leaf", "dependency"):
                if type(row["index"]) is not int or row["index"] != index:
                    raise ValueError("Invalid resident sequence")
            elif type(row["serial"]) is not int or row["serial"] != index + 1:
                raise ValueError("Invalid series sequence")
        if name in ("leaf", "dependency"):
            serial_peak = row["serialMemory"]["peakBytes"]
            if not positive(serial_peak) or serial_peak > job.peak_gib * GIB:
                raise ValueError("Missing or excessive serial memory peak")
        expected_files.update(trace(name, index, row))
        if index < 0:
            if any(field in row for field in ("elapsed_ns", "peak_bytes", "workload")):
                raise ValueError("Unexpected observation before sample zero")
            continue
        live = asdict(observations[index])
        if canonical({k: row[k] for k in live}) != canonical(live):
            raise ValueError("Recorded sample differs from live observation")
        if canonical([row[key] for key in clocks(name)]) != canonical(live["elapsed_ns"]):
            raise ValueError("Clock disagrees with live observation")
        peak = row["peakBytes"] if extra else row["memory"]["peakBytes"]
        if type(peak) is not int or peak != live["peak_bytes"]:
            raise ValueError("Inconsistent memory observation")
    if extra:
        exit_record = read(folder / "exit.json")
        expected_files["process.stderr"] = exit_record["stderrSha256"]
        if type(exit_record["exitCode"]) is not int or exit_record["exitCode"] != 0:
            raise ValueError("Resident process failed")
        resident.check_lifetime(job, observations, read(folder / "lifetime.json"))
    return expected_files


def inventory(folder):
    out = {}
    for path in sorted(folder.rglob("*")):
        if path.is_symlink() or not (path.is_file() or path.is_dir()):
            raise ValueError("Unexpected evidence entry")
        if path.is_file():
            if path.stat().st_nlink != 1:
                raise ValueError("Unexpected evidence alias")
            out[path.relative_to(folder).as_posix()] = digest(path)
    return out


def run(prefix, parent, output):
    output.mkdir()
    profile = cold.probe(parent)
    save(output / "probe.json", profile)
    if profile["obstacles"]:
        raise ValueError("Unqualified machine: " + ", ".join(profile["obstacles"]))
    cold.delegation(parent)
    commit = cold.clean_revision()
    prefix = prefix.resolve(strict=True)
    installed = cold.inventory(prefix)
    save(output / "session.json", dict(commit=commit, jobs=[asdict(j) for j in PLAN],
                                       installed=installed, scope="public development"))
    accounting.control(parent, output, commit)
    files = {name: digest(output / name) for name in (
        "session.json", "probe.json", "accounting.json", "accounting.stderr")}
    if cold.clean_revision() != commit or cold.probe(parent) != profile:
        raise ValueError("Changed host or revision after accounting control")
    rows = []
    progress = sha256()
    with (output / "progress.jsonl").open("x") as log:
        for job in PLAN:
            folder = output / job.name
            marker = dict(workload=job.name, complete=False)
            try:
                live = dispatch(job.name, prefix, parent, folder)
                checked = confirm(job, live, folder, commit, profile)
                checked.update(supporting_hashes(job, folder))
                files.update({f"{job.name}/{k}": v for k, v in checked.items()})
                if cold.clean_revision() != commit or cold.probe(parent) != profile:
                    raise ValueError("Changed host or revision")
                rows.extend(live)
                marker.update(complete=True, samples=len(live))
            except BaseException as failure:
                marker["error"] = f"{type(failure).__name__}: {failure}"
                raise
            finally:
                line = canonical(marker)
                print(line, file=log, flush=True)
                progress.update((line + "\n").encode())
    files["progress.jsonl"] = progress.hexdigest()
    metrics, breaches = summarize(rows)
    if breaches or cold.inventory(prefix) != installed:
        raise ValueError("Budget breach or changed installation")
    archive = inventory(output)
    if archive != files:
        raise ValueError("Changed raw transcript or log")
    save(output / "summary.json", dict(commit=commit, metrics=metrics, observations=len(rows),
                                       scope="public development"))
    archive["summary.json"] = digest(output / "summary.json")
    save(output / "checksums.json", archive)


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
    print("Public series collected. No release decision.")
