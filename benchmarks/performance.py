"""Public development controls for section C of docs/evaluation.md.

The runner owns the clock and the evidence checks. The reducer below
checks their complete ordered observations. It cannot attest a runner,
audit a proof or confer release credit.
"""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
from statistics import median
import sys


GIB = 1 << 30
MS = 1_000_000
CGROUP = Path("/sys/fs/cgroup")


@dataclass(frozen=True)
class Workload:
    name: str
    samples: int
    limits_ms: tuple[tuple[str, int], ...]
    peak_gib: int = 4


# Only the two worker startup clocks are nested in the same execution.
PLAN = (
    Workload("cold", 30, (("verify", 6000),)),
    Workload("worker", 30, (("handshake", 15000), ("first", 17000))),
    Workload("warm", 100, (("verify", 600),)),
    Workload("edit", 100, (("recheck", 750),)),
    Workload("parse", 100, (("ast", 100),)),
    Workload("compile", 100, (("lean", 1000),)),
    Workload("local", 100, (("lookup", 25),)),
    Workload("semantic", 100, (("lookup", 500),)),
    Workload("forward", 100, (("convert", 100),)),
    Workload("reverse", 100, (("convert", 1000),)),
    Workload("project", 20, (("full", 180000),), 8),
    Workload("leaf", 100, (("incremental", 2000),), 8),
    Workload("dependency", 100, (("incremental", 45000),), 8),
)


@dataclass(frozen=True)
class Observation:
    workload: str
    index: int
    elapsed_ns: tuple[int, ...]
    peak_bytes: int
    # Only set after all workload-specific evidence checks, including
    # the independent serial comparison for incremental observations.
    checked: bool


def positive(value):
    return type(value) is int and value > 0


def summarize(rows):
    """Reduce one uninterrupted series. Keep all limit violations."""
    return _reduce(PLAN, rows)


def summarize_workload(name, rows):
    """Apply the same controls to a single public development run."""
    job = next((job for job in PLAN if job.name == name), None)
    if job is None:
        raise ValueError("Unknown workload")
    return _reduce((job,), rows)


def _reduce(plan, rows):
    rows = iter(rows)
    metrics, breaches = {}, []
    for job in plan:
        series = [[] for _ in job.limits_ms]
        peak = 0
        for index in range(job.samples):
            row = next(rows, None)
            if (not isinstance(row, Observation) or row.workload != job.name
                    or type(row.index) is not int or row.index != index):
                raise ValueError(f"Missing or misordered sample {job.name}/{index}")
            if (row.checked is not True or not positive(row.peak_bytes)
                    or type(row.elapsed_ns) is not tuple or len(row.elapsed_ns) != len(series)
                    or not all(map(positive, row.elapsed_ns))):
                raise ValueError(f"Incomplete observation {job.name}/{index}")
            if job.name == "worker" and row.elapsed_ns[1] < row.elapsed_ns[0]:
                raise ValueError("First result predates handshake")
            for column, duration in zip(series, row.elapsed_ns, strict=True):
                column.append(duration)
            peak = max(peak, row.peak_bytes)
        if peak > job.peak_gib * GIB:
            breaches.append(job.name + ".memory")
        for (name, limit), values in zip(job.limits_ms, series, strict=True):
            label = job.name + "." + name
            rank = (95 * len(values) + 99) // 100
            p95 = sorted(values)[rank - 1]
            metrics[label] = dict(count=len(values), p95Ns=p95, medianNs=median(values),
                                  maxPeakBytes=peak)
            if p95 > limit * MS:
                breaches.append(label)
    end = object()
    if next(rows, end) is not end:
        raise ValueError("Unexpected sample after the final workload")
    return metrics, breaches



def read_limit(path):
    """Do not interpret an unreadable limit as unlimited."""
    try:
        return path.read_text(encoding="ascii").strip()
    except (OSError, UnicodeError):
        return None


def cpu_obstacles(quota, cores):
    reasons = []
    fields = (quota or "").split()
    if (len(fields) != 2 or not fields[1].isascii() or not fields[1].isdecimal()
            or int(fields[1]) <= 0 or (fields[0] != "max" and
            (not fields[0].isascii() or not fields[0].isdecimal()
             or int(fields[0]) < 4 * int(fields[1])))):
        reasons.append("CPU quota below four cores or unavailable")
    if (len(cores) != 4 or any(not v or not v.isascii() or not v.isdecimal()
                               for pair in cores for v in pair)
            or len({tuple(map(int, pair)) for pair in cores if len(pair) == 2}) != 4):
        reasons.append("Four distinct physical cores not established")
    return reasons


def probe():
    """Read-only Linux observations. No mutation of the host controller."""
    machine = dict(system=platform.system(), machine=platform.machine(),
                   kernel=platform.release(), processorIds=sorted(os.sched_getaffinity(0)),
                   memoryMax=read_limit(CGROUP / "memory.max"),
                   cpuMax=read_limit(CGROUP / "cpu.max"),
                   controllers=read_limit(CGROUP / "cgroup.controllers"),
                   subtree=read_limit(CGROUP / "cgroup.subtree_control"),
                   current=read_limit(Path("/proc/self/cgroup")),
                   memoryPeak=(CGROUP / "memory.peak").is_file(),
                   readOnly=bool(os.statvfs(CGROUP).f_flag & os.ST_RDONLY))
    ids = machine["processorIds"]
    cores = [[read_limit(Path(f"/sys/devices/system/cpu/cpu{n}/topology") / key)
              for key in ("physical_package_id", "core_id")] for n in ids]
    machine["physicalCores"] = cores
    reasons = cpu_obstacles(machine["cpuMax"], cores)
    if machine["system"] != "Linux" or machine["machine"] != "x86_64":
        reasons.append("Requires Linux x86-64")
    if len(machine["processorIds"]) != 4:
        reasons.append("No four-core affinity")
    memory = machine["memoryMax"]
    if memory != "max" and (not memory or not memory.isdecimal() or int(memory) < 32 * GIB):
        reasons.append("Memory limit below 32 GiB or unavailable")
    if machine["readOnly"] or not machine["memoryPeak"]:
        reasons.append("Fresh cgroup v2 memory.peak accounting unavailable")
    return {"observations": machine, "obstacles": reasons}


if __name__ == "__main__":
    result = probe()
    print(json.dumps(result, sort_keys=True, indent=2))
    sys.exit(3 if result["obstacles"] else 0)
