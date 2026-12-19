"""Exercise all public retrieval goals without a machine qualification or performance score."""

from copy import deepcopy
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import time

from benchmarks import batch, cold, goals, handshake, semantic


def reject(validator, frame, *args):
    try:
        validator(json.dumps(frame), *args)
    except (ValueError, AssertionError):
        return
    raise ValueError("Accepted an altered lookup")


def local():
    command = [batch.BINARY, "local"]
    sources = goals.sources()
    for bad in (sources[:-1], b"x" + sources[1:] + b"next\n", sources, sources + b"oops\n"):
        proc = subprocess.run(command, input=bad, capture_output=True, timeout=120)
        if not proc.returncode or not proc.stderr or proc.stdout:
            raise ValueError("Changed lookup inventory accepted")
    proc = subprocess.run(command, input=sources + b"next\n" * 101,
                          check=True, capture_output=True, timeout=120)
    lines = proc.stdout.splitlines()
    if proc.stderr or len(lines) != 101:
        raise ValueError("Incomplete local lookup")
    previous = None
    hashes = sha256()
    for serial, line in enumerate(lines):
        previous, _ = batch.validate(line, "local", serial, previous)
        hashes.update(bytes.fromhex(previous))
    for change in ("revision", "index", "verified", "rank", "premise"):
        frame = json.loads(lines[10])
        report = frame["result"]["Ok"]
        candidate = report["goals"][0]["candidates"][0]
        if change == "rank":
            candidate["rank"] += 1
        elif change == "premise":
            candidate["evidence"].reverse()
        else:
            report[change] = True if change == "verified" else "0" * 64
        reject(batch.validate, frame, "local", 10)
    print("Local warmup + 100 goals, ordered result SHA-256", hashes.hexdigest(), flush=True)
    print("Rejected four input and five response mutations", flush=True)


def exercise(prefix):
    files = cold.inventory(prefix)
    lock = json.loads((cold.ROOT / "docs/release/linux-build.json").read_bytes())
    for name, pin in lock["artifacts"].items():
        if files[name]["sha256"] != pin:
            raise ValueError(f"Changed installation file {name}")
    hashes = sha256()
    with subprocess.Popen(**semantic.launch(prefix), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as proc:
        try:
            for serial in range(-1, 101):
                out = io.BytesIO()
                handshake.transmit(proc, semantic.packet(serial), time.monotonic_ns(), out)
                data = out.getvalue()
                semantic.validate(data, serial)
                if serial < 0:
                    continue
                frame = json.loads(data)
                result = frame["result"]
                hashes.update(json.dumps(result["search"], sort_keys=True).encode())
                if serial == 10:
                    for change in ("id", "timing", "audit", "goal", "premise", "term",
                                   "order", "type", "verified", "unresolved", "context"):
                        mutant = deepcopy(frame)
                        record = mutant["result"]
                        query = record["search"]["query"]
                        rows = query["candidates"]
                        if change == "id":
                            mutant["id"] -= 1
                        elif change == "timing":
                            record["timingsNs"]["search"] = 0
                        elif change == "audit":
                            record["declarations"].clear()
                        elif change == "goal":
                            query["target"] = "x + z ≤ x + w"
                        elif change == "premise":
                            query["context"][-1]["type"] = "w ≤ z"
                        elif change == "term":
                            rows[0]["term"] = "add_le_add h1 h0"
                        elif change == "order":
                            rows.reverse()
                        elif change == "type":
                            rows[0]["type"] = "False"
                        elif change == "verified":
                            rows[0]["verified"] = True
                        elif change == "unresolved":
                            rows[-1]["remaining"].pop()
                        else:
                            query["context"][0]["type"] = "ℝ"
                        reject(semantic.validate, mutant, serial)
            proc.stdin.close()
            cold.wait_for_exit(proc, time.monotonic_ns())
            if proc.wait() or proc.stdout.read(1) or proc.stderr.read(1):
                raise ValueError("Worker exit or extra output")
        except BaseException:
            proc.kill()
            raise
    if cold.inventory(prefix) != files:
        raise ValueError("Installation changed")
    print("Semantic warmup + 100 goals, ordered search SHA-256", hashes.hexdigest())
    print("Rejected eleven mutations. Both candidate inventories remain unverified. No score.")


if __name__ == "__main__":
    local()
    exercise(Path(sys.argv[1]).resolve(strict=True))
