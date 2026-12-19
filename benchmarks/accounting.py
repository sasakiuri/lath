"""Observe two different descendant charges in one fresh cgroup before public runs."""

import argparse
from io import BytesIO
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

from benchmarks import cold, handshake, resident
from tools.install import digest


CHILD = Path(__file__).with_name("charge.py").resolve()
ARGV = (sys.executable, "-I", "-S", "-B", str(CHILD))
PHASES = (("ready", 0), ("large", 64 << 20), ("release", 0), ("small", 8 << 20))


def request(proc, phase):
    frame = BytesIO()
    handshake.transmit(proc, phase.encode() + b"\n", time.monotonic_ns(), frame)
    return frame.getvalue().decode("ascii")


def observe(proc, group, phase, size):
    reply = request(proc, phase)
    command, parent, child, charge = reply.split()
    pids = sorted(cold.counter(p) for p in (group / "cgroup.procs").read_text().splitlines())
    if (command != phase or cold.counter(parent) != proc.pid or cold.counter(charge) != size
            or cold.counter(child) == proc.pid or pids != sorted([proc.pid, int(child)])):
        raise ValueError("Unexpected process tree or charge")
    return dict(reply=reply, pids=pids, current=cold.counter((group / "memory.current").read_text()))


def check(rows, lifetime):
    if list(rows) != [phase for phase, _ in PHASES]:
        raise ValueError("Incomplete memory control")
    ready, large, released, small = (rows[k]["current"] for k, _ in PHASES)
    high, low = rows["large"]["peakBytes"], rows["small"]["peakBytes"]
    maximum = lifetime["peakBytes"]
    if not all(type(n) is int and n > 0 for n in (ready, large, released, small, high, low, maximum)):
        raise ValueError("Invalid memory control counter")
    if any(row["pids"] != rows["ready"]["pids"] for row in rows.values()):
        raise ValueError("Changed process tree")
    for phase, size in PHASES:
        if size and (rows[phase]["current"] < size or rows[phase]["stats"]["anon"] < size):
            raise ValueError("Missing anonymous descendant charge")
    if not (ready < large and released < small < large):
        raise ValueError("Missing descendant charge or release")
    if not (large <= high <= maximum and small <= low < high):
        raise ValueError("Peak windows or lifetime do not reflect the two charges")


def control(parent, output, commit):
    """Run outside the timing series. Never change existing groups or their controls."""
    record = dict(commit=commit, helperSha256=digest(CHILD), phases={}, complete=False)
    errors = output / "accounting.stderr"
    try:
        with cold.fresh_leaf(parent, "accounting") as group:
            with cold.child_placement(group) as placement, errors.open("xb") as stderr:
                with subprocess.Popen(ARGV, **placement, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                      stderr=stderr, env={}, start_new_session=True) as proc:
                    try:
                        for phase, size in PHASES:
                            row = record["phases"][phase] = {}
                            if size:
                                with resident.peak_window(group, row):
                                    row.update(observe(proc, group, phase, size))
                            else:
                                row.update(observe(proc, group, phase, size))
                        proc.stdin.close()
                        record["exitCode"] = proc.wait(timeout=30)
                        if record["exitCode"] or errors.stat().st_size or proc.stdout.read(1):
                            raise ValueError("Unexpected accounting helper exit or output")
                    finally:
                        if proc.returncode is None:
                            # Only signal our own unreaped session leader and its descendant.
                            try:
                                os.killpg(proc.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            proc.wait()
            record["lifetime"] = cold.memory(group)
            check(record["phases"], record["lifetime"])
        record["complete"] = True
    except BaseException as error:
        record["failure"] = f"{type(error).__name__}: {error}"
        raise
    finally:
        with (output / "accounting.json").open("x") as log:
            print(json.dumps(record), file=log)


def run(parent, output):
    output.mkdir()
    profile = cold.probe(parent)
    with (output / "probe.json").open("x") as log:
        print(json.dumps(profile, sort_keys=True), file=log)
    if profile["obstacles"]:
        raise ValueError("Unqualified machine: " + ", ".join(profile["obstacles"]))
    commit = cold.clean_revision()
    control(parent, output, commit)
    if cold.clean_revision() != commit or cold.probe(parent) != profile:
        raise ValueError("Changed accounting environment")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        run(args.delegation, args.output)
    except (ValueError, OSError, subprocess.SubprocessError) as failure:
        raise SystemExit(str(failure))
    print("Observed separate peak windows. Independent accounting review is required.")
