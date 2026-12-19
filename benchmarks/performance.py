"""Public development controls for section C of docs/evaluation.md.

The runner owns the clock and the evidence checks. The reducer below
checks their complete ordered observations. It cannot attest a runner,
audit a proof or confer release credit.
"""

import argparse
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


def sufficient_cpu(quota):
    fields = (quota or "").split()
    if len(fields) != 2:
        return False
    maximum, period = fields
    if not period.isascii() or not period.isdecimal() or int(period) <= 0:
        return False
    return maximum == "max" or (maximum.isascii() and maximum.isdecimal()
                               and int(maximum) >= 4 * int(period))


def cpu_obstacles(quota, cores, *, hierarchy_root=False):
    reasons = []
    if not hierarchy_root and not sufficient_cpu(quota):
        reasons.append("CPU quota below four cores or unavailable")
    if (len(cores) != 4 or any(not v or not v.isascii() or not v.isdecimal()
                               for pair in cores for v in pair)
            or len({tuple(map(int, pair)) for pair in cores if len(pair) == 2}) != 4):
        reasons.append("Four distinct physical cores not established")
    return reasons


def covers(mask, ids):
    """Check kernel CPU ranges without allocating an array the size of a CPU ID."""
    missing = set(ids)
    last = -1
    for part in (mask or "").split(","):
        bounds = part.split("-")
        if len(bounds) > 2 or not all(n.isascii() and n.isdecimal() for n in bounds):
            return False
        low, high = int(bounds[0]), int(bounds[-1])
        if low <= last or high < low:
            return False
        missing.difference_update(n for n in ids if low <= n <= high)
        last = high
    return not missing


def hierarchy(current, parent):
    """Identify one visible cgroup2 hierarchy and both paths in that view."""
    mounts = []
    for line in (read_limit(Path("/proc/self/mountinfo")) or "").splitlines():
        info, _, kind = line.partition(" - ")
        fields = info.split()
        if len(fields) < 6 or not kind:
            raise ValueError("Unknown mount layout")
        target = Path(fields[4])
        if target.is_relative_to(CGROUP):
            mounts.append((fields[3], target, kind.split()[0]))
    if mounts != [("/", CGROUP, "cgroup2")]:
        raise ValueError("Missing, remounted or obscured cgroup v2 hierarchy")
    groups = [s[3:] for s in (current or "").splitlines() if s.startswith("0::/")]
    if len(groups) != 1 or str(Path(groups[0])) != groups[0] or groups[0].startswith("//"):
        raise ValueError("Unknown supervisor cgroup")
    supervisor = CGROUP / groups[0][1:]
    if parent is not None and supervisor.is_relative_to(parent):
        raise ValueError("Measurement requires a separate private delegation")
    paths = {CGROUP}
    for path in (supervisor, parent):
        if path is None:
            continue
        if (not path.is_relative_to(CGROUP) or ".." in path.parts
                or path.resolve(strict=True) != path or not path.is_dir()):
            raise ValueError("Invalid cgroup path")
        paths.update(p for p in (path, *path.parents) if p.is_relative_to(CGROUP))
    return sorted(paths)


def inspect_limits(machine, parent, reasons):
    levels = machine["levels"]
    enabled = {}
    ids = machine["processorIds"]
    if parent == CGROUP:
        reasons.append("Measurement requires a private delegation")
        parent = None
    for path in hierarchy(machine["current"], parent):
        name = "/" + path.relative_to(CGROUP).as_posix() if path != CGROUP else "/"
        files = set(os.listdir(path))
        # Only the actual hierarchy root lacks the non-root controller files.
        # A cgroup namespace can instead expose a constrained domain at "/".
        root = path == CGROUP and files.isdisjoint({
            "cgroup.type", "cgroup.events", "cpu.max", "memory.max", "memory.peak"})
        row = levels[name] = {
            "type": "root" if root else read_limit(path / "cgroup.type"),
            "controllers": read_limit(path / "cgroup.controllers"),
            "subtree": read_limit(path / "cgroup.subtree_control"),
            "cpuMax": read_limit(path / "cpu.max"),
            "memoryMax": read_limit(path / "memory.max"),
            "effective": read_limit(path / "cpuset.cpus.effective"),
            "memoryPeak": (path / "memory.peak").is_file(),
        }
        if (not {"cgroup.procs", "cgroup.stat"} <= files or row["subtree"] is None
                or row["controllers"] is None or (not root and row["type"] != "domain")):
            raise ValueError(f"Incomplete cgroup domain at {name}")
        enabled[path] = set(row["subtree"].split())
        available = set(row["controllers"].split())
        if not enabled[path] <= available or (root and not {"cpu", "memory"} <= available):
            raise ValueError(f"Unknown controllers at {name}")
        # If a controller stops at an ancestor, its limit still applies.
        # Check any exposed file even if it was not expected at this level.
        required = enabled[path.parent] if path != CGROUP else {"cpu", "memory"} | available
        if path == CGROUP:
            reasons.extend(cpu_obstacles(row["cpuMax"], machine["physicalCores"], hierarchy_root=root))
        elif "cpu" in required or "cpu.max" in files:
            if not sufficient_cpu(row["cpuMax"]):
                reasons.append(f"CPU quota below four cores or unavailable at {name}")
        if not root and ("memory" in required or "memory.max" in files):
            memory = row["memoryMax"] or ""
            if memory != "max" and not (memory.isascii() and memory.isdecimal() and int(memory) >= 32 * GIB):
                reasons.append(f"Memory limit below 32 GiB or unavailable at {name}")
        if "cpuset" in required or "cpuset.cpus.effective" in files:
            if not covers(row["effective"], ids):
                reasons.append(f"Selected CPUs unavailable at {name}")
        if path == parent and ("memory" not in enabled[path] or not row["memoryPeak"]):
            reasons.append("Fresh cgroup v2 memory.peak accounting unavailable")
        if path == CGROUP and parent is None and not row["memoryPeak"]:
            reasons.append("Supply a delegation to check cgroup v2 memory.peak")


def probe(parent=None):
    """Observe the supervisor and the proposed measurement subtree without writes."""
    machine = dict(system=platform.system(), machine=platform.machine(),
                   kernel=platform.release(), processorIds=sorted(os.sched_getaffinity(0)),
                   current=read_limit(Path("/proc/self/cgroup")),
                   delegation=str(parent) if parent is not None else None, levels={},
                   readOnly=bool(os.statvfs(CGROUP).f_flag & os.ST_RDONLY))
    ids = machine["processorIds"]
    cores = [[read_limit(Path(f"/sys/devices/system/cpu/cpu{n}/topology") / key)
              for key in ("physical_package_id", "core_id")] for n in ids]
    machine["physicalCores"] = cores
    reasons = []
    if machine["system"] != "Linux" or machine["machine"] != "x86_64":
        reasons.append("Requires Linux x86-64")
    if len(ids) != 4:
        reasons.append("No four-core affinity")
    if machine["readOnly"]:
        reasons.append("Read-only cgroup filesystem")
    try:
        inspect_limits(machine, parent, reasons)
    except (OSError, ValueError) as error:
        reasons.append(f"Cannot verify controller paths: {error}")
    return {"observations": machine, "obstacles": reasons}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("delegation", type=Path, nargs="?")
    result = probe(parser.parse_args().delegation)
    print(json.dumps(result, sort_keys=True, indent=2))
    sys.exit(3 if result["obstacles"] else 0)
