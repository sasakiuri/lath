"""Compare fresh-process and persistent verification of the same Lath edits."""

import argparse
import hashlib
import json
import os
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from benchmarks.architecture import EXAMPLE, command, environment, peak_rss
from lath.backend import LeanWorker
from lath.check import revision, statement
from lath.editor import replace_step
from lath.mir import export
from lath.syntax import parse
from lath.verify import ROOT, verify


def live_memory() -> list[dict]:
    """Linux RSS snapshots for this benchmark and its active subprocess tree."""
    pending = [os.getpid()]
    records = []
    while pending:
        pid = pending.pop()
        base = Path("/proc") / str(pid)
        try:
            fields = dict(line.split(":", 1) for line in (base / "status").read_text().splitlines())
            records.append(
                {
                    "name": fields["Name"].strip(),
                    "rssBytes": int(fields["VmRSS"].split()[0]) * 1024,
                    "peakBytes": int(fields["VmHWM"].split()[0]) * 1024,
                }
            )
            children = (base / "task" / str(pid) / "children").read_text()
            pending.extend(map(int, children.split()))
        except (OSError, KeyError, ValueError):
            continue
    return records


def samples(values: list[int]) -> dict:
    if any(type(x) is not int or x < 0 for x in values):
        raise RuntimeError("Invalid nanosecond timing")
    return {"count": len(values), "samplesNs": values, "medianNs": median(values)}


def benchmark(repeats: int = 3) -> dict:
    if repeats < 1:
        raise ValueError("repeats must be positive")
    source = (ROOT / f"{EXAMPLE}.lath").read_text(encoding="utf-8")
    doc = parse(source)
    claim = doc[0].claim
    expected = statement(claim)
    original = revision(source)
    env = environment()
    env["architectureSha256"] = env.pop("benchmarkSha256")
    env.update(
        benchmarkSha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        workerSourceSha256={
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted((ROOT / "backends/lean").glob("*.lean"))
        },
        lean=command(["lean", "--version"]).strip(),
        lake=command(["lake", "--version"]).strip(),
    )
    stages = {}
    memory = {}
    report = {
        "environment": env,
        "input": {"path": EXAMPLE + ".lath", "lathSha256": original, "statement": expected},
        "repeats": repeats,
        "stages": stages,
        "memory": memory,
        "method": [
            "Serial wall times. Fresh Lean runs precede one worker session. OS caches are not cleared.",
            "Both paths fully verify the original, then alternate s1 auto/hab against the original.",
            "Worker launch includes imports and the capabilities exchange. First verify follows it.",
            "Worker timings are nested in wall time. Elaboration includes parsing and kernel checks.",
            "Only the separate search stage requests candidates. These suggestions are unverified.",
            "MIR export includes local analysis of a parsed document after one untimed warmup.",
            "Live RSS snapshots use Linux procfs. Peaks are per-process lifetime high-water marks.",
            "Child peaks from getrusage are cumulative across finished children, never summed.",
        ],
    }

    export(doc, source)
    times = []
    for _ in range(repeats):
        start = perf_counter_ns()
        mir = export(doc, source)
        times.append(perf_counter_ns() - start)
        if mir["revision"] != original or mir["diagnostics"] or mir["obligations"]:
            raise RuntimeError("Unexpected MIR export")
    stages["mirExport"] = samples(times)
    report["mirVersion"] = mir["version"]

    def verify_group(label, backend=None, *, count=repeats, edit=False, search=False):
        text = source
        against = source if edit else None
        requested = (claim.name,) if search else ()
        times = []
        internal = {"elaboration": [], "audit": []}
        if search:
            internal["search"] = []
        for index in range(count):
            start = perf_counter_ns()
            if edit:
                reason = "hab" if index % 2 else "auto"
                text = replace_step(text, claim.name, "s1", f"a ≤ b  by {reason}")
            result = verify(text, against=against, backend=backend, search=requested)
            times.append(perf_counter_ns() - start)
            lean = result["lean"]
            if not result["verified"] or lean["status"] != "accepted":
                raise RuntimeError(f"{label} verification failed: {lean}")
            if (
                not result["statementPreserved"]
                or result["baselineRevision"] != original
                or result["revision"] != revision(text)
                or [(d["name"], d["statement"]) for d in result["declarations"]]
                != [(claim.name, expected)]
            ):
                raise RuntimeError(f"{label} changed the source or statement")
            axioms = lean["axioms"]
            if set(axioms) != {claim.name} or axioms != report.setdefault("axioms", axioms):
                raise RuntimeError(f"{label} changed the axiom audit")
            if backend is not None:
                for key, values in internal.items():
                    values.append(lean["timingsNs"][key])
            if search:
                outcome = lean["search"][claim.name]
                report.setdefault("search", []).append(
                    {
                        "status": outcome["status"],
                        "work": outcome["work"],
                        "budget": outcome["budget"],
                        "metaChecked": [
                            c["lemma"] for c in outcome["candidates"] if c["metaChecked"]
                        ],
                    }
                )
        stages[label] = samples(times)
        if backend is not None:
            stages[label]["reported"] = {k: samples(v) for k, v in internal.items()}
            memory[label] = live_memory()

    verify_group("freshVerify")
    verify_group("freshEditAndReverify", edit=True)
    memory["peakAfterFresh"] = peak_rss()

    start = perf_counter_ns()
    with LeanWorker() as worker:
        info = worker.request("capabilities", {})
        launch = samples([perf_counter_ns() - start])
        launch["reported"] = {"imports": samples([info["timingsNs"]["imports"]])}
        stages["workerLaunch"] = launch
        env["worker"] = {k: v for k, v in info.items() if k != "timingsNs"}
        memory["workerLaunch"] = live_memory()
        verify_group("firstVerify", worker, count=1)
        verify_group("workerVerify", worker)
        verify_group("workerEditAndReverify", worker, edit=True)
        verify_group("workerVerifyWithSearch", worker, search=True)

    memory["peakAfterBoth"] = peak_rss()
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=3)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    print(json.dumps(benchmark(args.repeats), indent=2))


if __name__ == "__main__":
    main()
