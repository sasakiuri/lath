"""Public warm checks on one installed worker per series. No release decision."""

import argparse
from contextlib import contextmanager
from dataclasses import asdict
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from benchmarks import cold, handshake
from benchmarks.performance import PLAN, GIB, Observation, positive
from tests import qualification_service as service, qualification_toolchain as commands
from tests.qualification_modules import unique
from tools.install import digest


DIRECT = "a ≤ b  by hab"
AUTOMATIC = "a ≤ b  by auto"
ALTERNATE = "35f96cd2657fef3e25a0c7af4b7ac4a84f1188d843f28ef3a45af8f7b038d719"
ALTERNATE_SNAPSHOT = "e9b7ed918276a988c3d8ead164d0f49e5b15d867acf72f2a5e7bb27124b7f253"
NO_CHANGE = {"added": [], "removed": []}


def request(job, index):
    """Start both sessions with a complete warmup on the original bytes."""
    if index == -1 or job == "warm":
        return service.frame("verify", {"source": cold.STRICT.read_text(), "unit": cold.STRICT.name},
                             identifier=index + 2)
    if job != "edit" or index < 0:
        raise ValueError("Invalid edit")
    reverse = index % 2
    source = cold.STRICT.read_text()
    if reverse:
        source = source.replace(DIRECT, AUTOMATIC)
    params = dict(unit=cold.STRICT.name, source=source, revision=service.digest(source),
                  declaration="strict_bound", step="s1", replacement=DIRECT if reverse else AUTOMATIC)
    return service.frame("try", params, identifier=index + 2)


def check_exchange(proof, revision, last):
    if (proof["revision"] != revision or proof["diagnostics"]
            or commands.ToolchainTests().checked(proof, ["strict_bound"]) != cold.PROOF):
        raise ValueError("Changed public proof")
    for which in ("first", "second"):
        current = proof[which]["request"]["id"]
        if type(current) is not int or current <= last:
            raise ValueError("Reused or stale worker evidence")
        last = current
    return last


def validate(packet, line, last):
    reply = json.loads(line, object_pairs_hook=unique)
    method = packet["method"]
    commands.ToolchainTests().envelope(reply, method, 0, ident=packet["id"])
    service.ServiceTests().envelope(reply)
    source = packet["params"]["source"]
    revision = service.digest(source)
    snapshot = {cold.SOURCE: cold.SNAPSHOT, ALTERNATE: ALTERNATE_SNAPSHOT}[revision]
    if (type(reply["id"]) is not int or reply["diagnostics"] or reply["snapshot"] != snapshot
            or reply["revisions"] != {cold.STRICT.name: revision} or reply["error"] is not None):
        raise ValueError("Unexpected resident verification reply")
    result = reply["result"]
    if method == "verify" and revision == cold.SOURCE:
        return check_exchange(result, revision, last)
    if method != "try":
        raise ValueError("Unexpected resident workload")
    old, new, target = ((DIRECT, AUTOMATIC, ALTERNATE) if revision == cold.SOURCE
                        else (AUTOMATIC, DIRECT, cold.SOURCE))
    start = source.encode().index(old.encode())
    expected = dict(before=old, after=new, span=[start, start + len(old.encode())])
    expected["class"] = "review"
    if (packet["params"]["revision"] != revision or packet["params"]["replacement"] != new
            or result["diff"] != expected or result["source"] != source.replace(old, new)
            or service.digest(result["source"]) != target or result["revision"] != revision
            or result["verified"] is not True or result["applied"] is not False
            or result["stepAudit"] is not None or result["impacted"] != ["strict_bound"]
            or result["obligationDelta"] != NO_CHANGE or result["diagnostics"]
            or result["after"]["statementPreserved"] is not True
            or result["after"]["baselineRevision"] != revision):
        raise ValueError("Unexpected proof edit")
    for field in ("axiomDelta", "dependencyDelta"):
        if result[field] != {"strict_bound": NO_CHANGE} or result["after"][field] != result[field]:
            raise ValueError("Changed proof dependencies")
    last = check_exchange(result["before"], revision, last)
    return check_exchange(result["after"], target, last)


@contextmanager
def peak_window(group, row):
    """Reset a new kernel reader, preserving the separate lifetime counter."""
    if cold.counters(group / "cgroup.events", ("populated",))["populated"] != 1:
        raise ValueError("No resident process")
    # Linux memory.peak supports a reset local to an open file description.
    # Reading through a new fd after the write would return the lifetime peak.
    with (group / "memory.peak").open("r+b", buffering=0) as peak:
        if peak.write(b"0") != 1:
            raise ValueError("Failed to reset the peak reader")
        try:
            yield
        finally:
            peak.seek(0)
            row["peakBytes"] = cold.counter(peak.read().decode("ascii"))
            row["stats"] = cold.counters(group / "memory.stat", ("anon", "file", "kernel"))
            if not row["peakBytes"]:
                raise ValueError("Empty memory window")


def series(proc, group, job, output):
    last = -1
    observations = []
    with (output / "samples.jsonl").open("x") as log:
        for i in range(-1, job.samples):
            label = "warmup" if i == -1 else f"{i:03}"
            row = dict(index=i, checked=False, warmup=i == -1)
            try:
                frame = request(job.name, i)
                packet = service.encode(frame).encode()
                path = output / f"{label}.request"
                with path.open("xb") as file:
                    file.write(packet)
                row["requestSha256"] = digest(path)
                raw = output / f"{label}.json"
                with raw.open("xb") as file, peak_window(group, row):
                    row["wallNs"] = handshake.transmit(proc, packet, time.monotonic_ns(), file)
                row["responseSha256"] = digest(raw)
                last = validate(frame, raw.read_bytes(), last)
                if row["wallNs"] <= 0 or proc.poll() is not None:
                    raise ValueError("Bad clock or worker exited during the series")
                row.update(lastWorkerId=last, proofSha256=cold.PROOF, checked=True)
                if i >= 0:
                    obs = Observation(job.name, i, (row["wallNs"],), row["peakBytes"], True)
                    row.update(asdict(obs))
                    observations.append(obs)
            except BaseException as error:
                row["failure"] = f"{type(error).__name__}: {error}"
                raise
            finally:
                print(json.dumps(row, sort_keys=True), file=log, flush=True)
    return observations


def read_samples(folder):
    return [json.loads(line, object_pairs_hook=unique)
            for line in (folder / "samples.jsonl").read_bytes().splitlines()]


def check_lifetime(job, observations, lifetime, records):
    """Include every window, even a handshake or warmup outside the timed series."""
    peak = lifetime.get("peakBytes")
    if not positive(peak):
        raise ValueError("Missing resident lifetime peak")
    if peak > job.peak_gib * GIB:
        raise ValueError("Process tree exceeded the memory budget")
    extra = 2 if job.name == "semantic" else 1
    if len(records) != job.samples + extra or len(observations) != job.samples:
        raise ValueError("Missing resident memory window")
    for position, record in enumerate(records):
        window = record.get("peakBytes")
        if not positive(window) or window > peak:
            raise ValueError("Inconsistent resident memory window")
        stats = record.get("stats")
        if (not isinstance(stats, dict) or not {"anon", "file", "kernel"} <= stats.keys()
                or any(type(value) is not int or value < 0 for value in stats.values())):
            raise ValueError("Missing or invalid resident memory statistics")
        index = position - extra
        if index >= 0 and window != observations[index].peak_bytes:
            raise ValueError("Inconsistent resident memory accounting")


def capture(argv, path, parent, output, job, collect, *, cwd=None, env=None):
    """Apply the same process supervision to each public warm workload."""
    errors = output / "process.stderr"
    with TemporaryDirectory() as temp, cold.fresh_leaf(parent, 0) as group:
        with cold.child_placement(group) as placement, errors.open("xb") as stderr:
            with subprocess.Popen(argv, cwd=cwd or temp, env=env if env is not None else {"PATH": path},
                                  **placement,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr) as proc:
                try:
                    observations = collect(proc, group, job, output)
                    proc.stdin.close()
                    cold.wait_for_exit(proc, time.monotonic_ns())
                    os.set_blocking(proc.stdout.fileno(), False)
                    if proc.wait() or os.read(proc.stdout.fileno(), 1) or errors.stat().st_size:
                        raise ValueError("Unexpected process exit or extra output")
                except BaseException:
                    proc.kill()
                    raise
                finally:
                    with (output / "exit.json").open("x") as file:
                        print(json.dumps({"exitCode": proc.wait(), "stderrSha256": digest(errors)}),
                              file=file)
        lifetime = cold.memory(group)
        with (output / "lifetime.json").open("x") as file:
            print(json.dumps(lifetime, sort_keys=True), file=file)
        check_lifetime(job, observations, lifetime, read_samples(output))
        if list(Path(temp).iterdir()):
            raise ValueError("Resident process wrote files")
    return observations


def run(prefix, parent, output, workload):
    if workload not in ("warm", "edit"):
        raise ValueError("Unknown resident workload")
    job = next(job for job in PLAN if job.name == workload)
    host, pin, files, commit = cold.prepare(prefix, parent, output, workload)
    observations = capture([host, "serve", "--protocol", "2"], str(host.parent),
                           parent, output, job, series)
    if (digest(host) != pin or cold.clean_revision() != commit
            or cold.inventory(host.parent.parent) != files):
        raise ValueError("Resident measurement inputs changed")
    cold.finish(output, observations, workload)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workload", choices=("warm", "edit"), required=True)
    args = parser.parse_args()
    try:
        run(args.prefix, args.delegation, args.output, args.workload)
    except (ValueError, OSError, subprocess.SubprocessError, AssertionError) as failure:
        sys.exit(str(failure))
    print("Public", args.workload, "observations collected")
