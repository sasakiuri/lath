"""Unscored public clock and correspondence controls for both conversion directions."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from benchmarks import cold, translation as t, translation_build


def reject(frame, job, expected, last):
    try:
        t.validate(json.dumps(frame), job, 1, expected, last, frame["events"][-1][1])
    except (ValueError, AssertionError):
        return
    raise ValueError("Accepted an altered conversion")


def pair(client, prefix, job, expected, output):
    proc = subprocess.run([client, job], env=t.environment(prefix), input=b"next\n" * 2,
                          capture_output=True, timeout=1200)
    (output / f"{job}.jsonl").write_bytes(proc.stdout)
    (output / f"{job}.stderr").write_bytes(proc.stderr)
    if proc.returncode or proc.stderr or len(proc.stdout.splitlines()) != 2:
        raise ValueError(f"Bad conversion client exit {proc.returncode}: {proc.stderr[:500]!r}")
    last = -1
    for serial, raw in enumerate(proc.stdout.splitlines()):
        frame = json.loads(raw)
        _, last = t.validate(raw, job, serial, expected, last, frame["events"][-1][1])
    report = frame["report"]
    reject(frame, job, expected, last)
    for change in ("end", "verified", "type", "source", "axiom", "replay", "identity"):
        mutant = deepcopy(frame)
        data = mutant["report"]
        if change == "end":
            mutant["events"].pop(-2)
        elif change == "verified":
            data["verified"] = False
        elif change == "type":
            data["replay"]["first"]["result"]["declarations"][0]["typeExpr"]["root"] = 0
        elif change == "source":
            data["source"] += " "
        elif change == "axiom":
            data["replay"]["second"]["result"]["unapproved"]["larger"] = ["False"]
        elif change == "replay":
            data["replay"]["audit"]["audited"] = False
        else:
            mutant["serial"] = 0
        reject(mutant, job, expected, -1)
    different = dict(expected, dependencies=[])
    reject(frame, job, different, -1)
    target = report["import"]["source"] if job == "forward" else report["reconstructed"]
    print(job, "checked warmup and replay, target SHA-256", sha256(target.encode()).hexdigest())
    print(job, "refused stale IDs, seven mutations and a different original. No score.", flush=True)


def exercise(prefix, output):
    output.mkdir()
    commit = cold.clean_revision()
    files = cold.inventory(prefix)
    lock = json.loads((cold.ROOT / "docs/release/linux-build.json").read_bytes())
    if any(files[name]["sha256"] != pin for name, pin in lock["artifacts"].items()):
        raise ValueError("Unpinned installation")
    print("Public conversion checks", commit, flush=True)
    expected = t.independent(prefix, output)
    with TemporaryDirectory() as temp:
        client, build = translation_build.build(Path(temp) / "source", commit, prefix)
        print(json.dumps(build, sort_keys=True), flush=True)
        for job in t.ORDER:
            pair(client, prefix, job, expected, output)
        if t.digest(client) != build["binarySha256"]:
            raise ValueError("Altered benchmark client")
    if files != cold.inventory(prefix) or cold.clean_revision() != commit:
        raise ValueError("Changed inputs")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]))
