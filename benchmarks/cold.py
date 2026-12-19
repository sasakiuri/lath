"""Public section C CLI and worker startup probes. Never opens a sealed case or grants release credit."""

import argparse
from contextlib import contextmanager
from dataclasses import asdict
import json
import os
from pathlib import Path
import platform
import select
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from benchmarks import handshake
from benchmarks.performance import CGROUP, PLAN, Observation, probe, summarize_workload
from tests import qualification_service as service, qualification_toolchain as commands
from tests.qualification_modules import unique
from tools.install import digest
from tools.rebuild import inventory, revision


ROOT = Path(__file__).resolve().parents[1]
STRICT = ROOT / "examples/strict_bound.lath"
SOURCE = "03f63a2e7e0627f4f375dd362e3838018502381de3a7b5d262d9665e72c267de"
# Previously reviewed A04 endpoint, in addition to the live audit checks.
SNAPSHOT = "9cb57f1be45c6a2c9a70ada64dcc5bf125c82ca4e701925210d4d8e70e321056"
PROOF = "1f57c1e6e09125b942a7f9462a53ff4701621b3d6c1d557a2b1f61a6ee28a9c4"


def counter(text):
    value = text.strip()
    if not value.isascii() or not value.isdecimal():
        raise ValueError("Invalid cgroup counter")
    return int(value)


def counters(path, required):
    rows = {}
    for line in path.read_text(encoding="ascii").splitlines():
        key, value = line.split()
        if key in rows:
            raise ValueError(f"Duplicate counter {key}")
        rows[key] = counter(value)
    if not set(required) <= rows.keys():
        raise ValueError(f"Incomplete accounting in {path.name}")
    return rows


def memory(group):
    """Read a fresh leaf's lifetime peak after all its descendants exit."""
    if counters(group / "cgroup.events", ("populated",))["populated"]:
        raise ValueError("Descendants still running")
    peak = counter((group / "memory.peak").read_text(encoding="ascii"))
    events = counters(group / "memory.events", ("high", "max", "oom", "oom_kill"))
    stats = counters(group / "memory.stat", ("anon", "file", "kernel"))
    if not peak or any(events[k] for k in ("high", "max", "oom", "oom_kill")):
        raise ValueError(f"Invalid peak or memory pressure events: {peak}, {events}")
    return {"peakBytes": peak, "events": events, "exitStats": stats}


def delegation(parent):
    path = parent.resolve(strict=True)
    if path != parent or path == CGROUP or not path.is_relative_to(CGROUP):
        raise ValueError("Expected a dedicated delegated directory under /sys/fs/cgroup")
    if os.statvfs(path).f_flag & os.ST_RDONLY:
        raise ValueError("Read-only cgroup filesystem")
    if "memory" not in (path / "cgroup.subtree_control").read_text().split():
        raise ValueError("No memory controller delegated")
    if sum(1 for _ in Path("/proc/self/task").iterdir()) != 1:
        raise ValueError("Cold launch requires a single-threaded supervisor")
    return path


@contextmanager
def fresh_leaf(parent, index):
    """Never move the supervisor or change limits on existing groups."""
    group = delegation(parent) / f"lath-cold-{os.getpid()}-{index}"
    group.mkdir()
    try:
        if counter((group / "memory.peak").read_text(encoding="ascii")):
            raise ValueError("Used cgroup")
        yield group
    finally:
        # A leaked child prevents removal and fails the run. Never kill a
        # foreign process or silently reuse a prior group's counters.
        group.rmdir()


def validate(output, identifier=None):
    reply = json.loads(output, object_pairs_hook=unique)
    commands.ToolchainTests().envelope(reply, "verify", 0, ident=identifier)
    if type(reply["id"]) is not type(identifier):
        raise ValueError("Invalid verification identity")
    service.ServiceTests().envelope(reply)
    if (reply["snapshot"] != SNAPSHOT or reply["diagnostics"]
            or reply["revisions"] != {STRICT.name: SOURCE} or reply["error"] is not None):
        raise ValueError("Unexpected cold verification reply")
    proof = commands.ToolchainTests().checked(reply["result"], ["strict_bound"])
    if proof != PROOF:
        raise ValueError("Cold proof differs from the public endpoint")
    return {"snapshot": reply["snapshot"], "proofSha256": proof}


def wait_for_exit(proc, start):
    """Use pidfd readiness to avoid a polling delay on the timed path."""
    fd = os.pidfd_open(proc.pid)
    try:
        events = select.poll()
        events.register(fd, select.POLLIN)
        remaining = 600_000_000_000 - (time.monotonic_ns() - start)
        if remaining <= 0 or not events.poll((remaining + 999_999) // 1_000_000):
            raise subprocess.TimeoutExpired(proc.args, 600)
    finally:
        os.close(fd)


@contextmanager
def child_placement(group):
    """Move only the newly forked process before it starts the installed host."""
    fd = os.open(group / "cgroup.procs", os.O_WRONLY | os.O_CLOEXEC)
    try:
        def enter():
            # In the forked child before exec. Zero selects the writing
            # process. Its workers inherit membership even across setsid.
            if os.write(fd, b"0") != 1:
                raise OSError("Failed to enter the measurement cgroup")
            os.close(fd)

        yield dict(pass_fds=(fd,), preexec_fn=enter)
    finally:
        os.close(fd)


def capture(host, work, group, raw, record, argv, packets=None):
    """Include process startup, output, exit and every descendant in a fresh leaf."""
    worker = packets is not None
    with child_placement(group) as placement:
        with raw.open("xb") as output, raw.with_suffix(".stderr").open("xb") as error:
            start = time.monotonic_ns()
            try:
                with subprocess.Popen(argv, cwd=work, env={"PATH": str(host.parent)},
                                      **placement,
                                      stdin=subprocess.PIPE if worker else subprocess.DEVNULL,
                                      stdout=subprocess.PIPE if worker else output, stderr=error) as proc:
                    try:
                        if worker:
                            handshake.exchange(proc, packets, start, output, record)
                        wait_for_exit(proc, start)
                        if worker:
                            os.set_blocking(proc.stdout.fileno(), False)
                            if os.read(proc.stdout.fileno(), 1):
                                raise ValueError("Additional worker response")
                        record["exitCode"] = proc.wait()
                    except BaseException:
                        proc.kill()
                        raise
            finally:
                record["wallNs"] = time.monotonic_ns() - start
    record["memory"] = memory(group)
    record["stdoutSha256"] = digest(raw)
    record["stderrSha256"] = digest(raw.with_suffix(".stderr"))
    if record["exitCode"] or raw.with_suffix(".stderr").stat().st_size:
        raise ValueError("Cold verification failed")


def sample(host, work, group, raw, record, *, worker=False):
    """Run exactly one fresh process. Wall time includes spawn, output and exit."""
    argv = [host, "serve", "--protocol", "2"] if worker else [host, "verify", STRICT.name, "--json"]
    if worker:
        packets = handshake.requests(work / STRICT.name)
        raw.with_suffix(".requests").write_bytes(b"".join(packets))
    capture(host, work, group, raw, record, argv, packets if worker else None)
    if worker:
        hello, answer = raw.read_bytes().splitlines()
        record["importNs"] = handshake.capabilities(hello)
        record.update(validate(answer, identifier=2))
    else:
        record.update(validate(raw.read_bytes()))
    if digest(work / STRICT.name) != SOURCE or list(work.iterdir()) != [work / STRICT.name]:
        raise ValueError("Cold verification changed its input")


def clean_revision():
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT):
        raise ValueError("Dirty measurement checkout")
    return revision()


def finish(output, rows, workload="cold"):
    metrics, breaches = summarize_workload(workload, rows)
    report = dict(workload=workload, metrics=metrics, breaches=breaches)
    with (output / f"{workload}-summary.json").open("x") as file:
        print(json.dumps(report, sort_keys=True), file=file)
    if breaches:
        raise ValueError(f"{workload} limits exceeded: " + ", ".join(breaches))


def prepare(prefix, parent, output, workload):
    output.mkdir()
    observed = probe(parent)
    (output / "probe.json").write_text(json.dumps(observed, sort_keys=True) + "\n")
    if observed["obstacles"]:
        raise ValueError("Unqualified machine: " + ", ".join(observed["obstacles"]))
    delegation(parent)
    prefix = prefix.resolve(strict=True)
    host = prefix / "bin/lath"
    commit = clean_revision()
    lock = json.loads((ROOT / "docs/release/linux-build.json").read_bytes(), object_pairs_hook=unique)
    pin = lock["artifacts"]["bin/lath"]
    if host.resolve(strict=True) != host or digest(host) != pin or digest(STRICT) != SOURCE:
        raise ValueError("Host or public case changed")
    files = inventory(prefix)
    if files["SHA256SUMS"]["sha256"] != lock["artifacts"]["SHA256SUMS"]:
        raise ValueError("Unpinned installation")
    environment = {"hostSha256": pin, "manifestSha256": files["SHA256SUMS"]["sha256"],
                   "commit": commit, "sourceSha256": SOURCE, "platform": platform.platform(),
                   "workload": workload, "clock": "monotonic_ns", "cache": "fresh process, retained OS caches",
                   "memory": "fresh cgroup v2 memory.peak, including descendant charges and file cache"}
    if workload in ("project", "leaf", "dependency"):
        from benchmarks.project_evidence import INPUTS
        environment.update(sourceSha256=INPUTS)
    if workload == "semantic":
        from benchmarks.goals import INVENTORY
        environment.update(sourceSha256=INVENTORY, clock="Lean IO.monoNanosNow search")
    if workload in ("forward", "reverse"):
        from benchmarks.translation_build import PAIR
        name = "larger.lath" if workload == "forward" else "larger.lean"
        environment.update(sourceSha256=PAIR[name], pair=PAIR, clock="Rust Instant phase boundaries")
    if workload in ("leaf", "dependency"):
        environment.update(clock="Rust Instant around the complete locked project library call")
    if workload in ("warm", "edit", "semantic", "forward", "reverse", "leaf", "dependency"):
        environment["cache"] = "one full warmup, resident worker, retained OS caches"
        environment["memory"] = "per-fd cgroup v2 memory.peak reset plus lifetime tree peak"
    (output / "environment.json").write_text(json.dumps(environment, sort_keys=True) + "\n")
    return host, pin, files, commit


def run(prefix, parent, output, workload="cold"):
    if workload not in ("cold", "worker"):
        raise ValueError("Unknown startup workload")
    job = next(job for job in PLAN if job.name == workload)
    worker = job.name == "worker"
    host, pin, files, commit = prepare(prefix, parent, output, workload)
    observations = []
    with TemporaryDirectory() as temp, (output / "samples.jsonl").open("x") as log:
        work = Path(temp)
        (work / STRICT.name).write_bytes(STRICT.read_bytes())
        for i in range(job.samples):
            row = {"index": i, "checked": False}
            try:
                if digest(host) != pin or digest(work / STRICT.name) != SOURCE:
                    raise ValueError("Input changed before sample")
                with fresh_leaf(parent, i) as group:
                    suffix = "jsonl" if worker else "json"
                    sample(host, work, group, output / f"{i:02}.{suffix}", row, worker=worker)
                if digest(host) != pin or row["wallNs"] <= 0:
                    raise ValueError("Host or clock changed")
                elapsed = (row["handshakeNs"], row["firstNs"]) if worker else (row["wallNs"],)
                if elapsed[-1] > row["wallNs"]:
                    raise ValueError("Response after process exit")
                obs = Observation(job.name, i, elapsed, row["memory"]["peakBytes"], True)
                row.update(asdict(obs))
                observations.append(obs)
            except BaseException as error:
                row["failure"] = f"{type(error).__name__}: {error}"
                raise
            finally:
                log.write(json.dumps(row, sort_keys=True) + "\n")
                log.flush()
    if clean_revision() != commit or inventory(host.parent.parent) != files:
        raise ValueError("Measurement inputs changed during collection")
    finish(output, observations, workload)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workload", choices=("cold", "worker"), default="cold")
    args = parser.parse_args()
    try:
        collected = run(args.prefix, args.delegation, args.output, args.workload)
    except (ValueError, OSError, subprocess.SubprocessError, AssertionError) as failure:
        sys.exit(str(failure))
    print("Public", args.workload, "observations collected", len(collected))
