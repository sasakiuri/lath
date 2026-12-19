"""Public, audited single-declaration conversions with explicit clock boundaries."""

import argparse
from dataclasses import asdict
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from benchmarks import cold, handshake, resident, semantic, translation_build
from benchmarks.performance import PLAN, Observation
from lath.backend import ALLOWED, checked_result
from tests.qualification_explicit import compare_declaration
from tests.qualification_modules import unique
from tests.qualification_toolchain import ToolchainTests
from tools.install import digest


CHECK = ("baseline", "emit", "audit", "checked")
ORDER = {
    "forward": ("start", *CHECK, "import", "replay", *CHECK, "end"),
    "reverse": ("start", "replay", *CHECK, "end"),
}


def elapsed(workload, events, enclosing):
    labels, values = zip(*events, strict=True)
    if (labels != ORDER[workload] or any(type(t) is not int for t in values)
            or values[0] != 0 or any(a >= b for a, b in zip(values, values[1:]))
            or values[-1] > enclosing):
        raise ValueError("Incomplete or inconsistent conversion clocks")
    if workload == "reverse":
        # Include original Lean elaboration and reconstruction up to the replay.
        return values[1]
    start, baseline, emit, audit, checked, original = values[:6]
    return (baseline - start) + (audit - emit) + (original - checked)


def source(name):
    path = cold.ROOT / "examples" / name
    if digest(path) != translation_build.PAIR[name]:
        raise ValueError("Changed public conversion pair")
    return path.read_bytes().decode()


def independent(prefix, output):
    """Direct Lean original in a separate process before any measurement."""
    params = dict(names=["larger"], code=source("larger.lean"))
    request = dict(version=2, id=1, method="verify", params=params)
    packet = (json.dumps(request, ensure_ascii=False) + "\n").encode()
    (output / "original.request").write_bytes(packet)
    result = subprocess.run(**semantic.launch(prefix), input=packet, capture_output=True, timeout=600)
    (output / "original.json").write_bytes(result.stdout)
    (output / "original.stderr").write_bytes(result.stderr)
    if result.returncode or result.stderr or len(result.stdout.splitlines()) != 1:
        raise ValueError("Missing independent original")
    frame = json.loads(result.stdout, object_pairs_hook=unique)
    reply = frame["result"]
    if (set(frame) != {"version", "id", "result"} or type(frame["id"]) is not int
            or type(frame["version"]) is not int or frame["id"] != 1 or frame["version"] != 2
            or checked_result(reply, ["larger"], [], ALLOWED) is not reply
            or reply["status"] != "accepted" or reply["unapproved"] != {"larger": []}
            or reply["auxiliaries"] or reply["diagnostics"]):
        raise ValueError("Invalid independent original")
    return reply["declarations"][0]


def validate(raw, job, serial, expected, last, enclosing):
    frame = json.loads(raw, object_pairs_hook=unique)
    if (set(frame) != {"serial", "workload", "events", "report"} or frame["workload"] != job
            or type(frame["serial"]) is not int or frame["serial"] != serial):
        raise ValueError("Bad conversion frame")
    clock = elapsed(job, frame["events"], enclosing)
    report = frame["report"]
    language = "lath" if job == "forward" else "lean"
    name = "larger." + language
    test = ToolchainTests()
    actual = test.converted(report, language, source(name), "larger")
    compare_declaration(test, expected, actual)
    if report["unit"] != name or "by adding one" not in report["reconstructed"]:
        raise ValueError("Unexpected reconstruction")
    exchanges = []
    if job == "forward":
        original = report["original"]
        exchanges.extend((original["first"], original["second"], report["import"]["evidence"]))
    else:
        exchanges.append(report["original"]["evidence"])
    replay = report["replay"]
    exchanges.extend((replay["first"], replay["second"]))
    for exchange in exchanges:
        current = exchange["request"]["id"]
        if type(current) is not int or current <= last:
            raise ValueError("Replayed conversion evidence")
        last = current
    return clock, last


def environment(prefix):
    root = prefix.resolve(strict=True) / "lib/lath"
    return {"PATH": str(root / "bin"), "LEAN_SYSROOT": str(root)}


def series(proc, group, job, output, expected):
    last = -1
    observations = []
    with (output / "samples.jsonl").open("x") as log:
        for serial in range(job.samples + 1):
            row = dict(serial=serial, checked=False, warmup=serial == 0)
            try:
                path = output / f"{serial:03}.json"
                with path.open("xb") as raw, resident.peak_window(group, row):
                    row["transportNs"] = handshake.transmit(proc, b"next\n", time.monotonic_ns(), raw)
                row["rawSha256"] = digest(path)
                elapsed_ns, last = validate(path.read_bytes(), job.name, serial, expected, last,
                                            row["transportNs"])
                if proc.poll() is not None:
                    raise ValueError("Premature conversion exit")
                row.update(conversionNs=elapsed_ns, checked=True, lastWorkerId=last)
                if serial:
                    obs = Observation(job.name, serial - 1, (elapsed_ns,), row["peakBytes"], True)
                    observations.append(obs)
                    row.update(asdict(obs))
            except BaseException as error:
                row["failure"] = f"{type(error).__name__}: {error}"
                raise
            finally:
                print(json.dumps(row, sort_keys=True), file=log, flush=True)
    return observations


def run(prefix, parent, output, workload):
    if workload not in ORDER:
        raise ValueError("Unknown conversion direction")
    job = next(job for job in PLAN if job.name == workload)
    host, pin, files, commit = cold.prepare(prefix, parent, output, workload)
    expected = independent(prefix, output)
    with TemporaryDirectory() as temp:
        executable, metadata = translation_build.build(Path(temp) / "source", commit, prefix)
        (output / "instrumentation.json").write_text(json.dumps(metadata, sort_keys=True) + "\n")

        def collect(proc, group, job, output):
            return series(proc, group, job, output, expected)

        observations = resident.capture([executable, workload], "", parent, output, job, collect,
                                        env=environment(prefix))
        if digest(executable) != metadata["binarySha256"]:
            raise ValueError("Compiler changed during collection")
    if (digest(host) != pin or cold.clean_revision() != commit
            or cold.inventory(host.parent.parent) != files):
        raise ValueError("Changed measurement inputs")
    cold.finish(output, observations, workload)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workload", choices=tuple(ORDER), required=True)
    args = parser.parse_args()
    try:
        run(args.prefix, args.delegation, args.output, args.workload)
    except (ValueError, OSError, subprocess.SubprocessError, AssertionError) as failure:
        raise SystemExit(str(failure))
    print("Public", args.workload, "observations collected")
