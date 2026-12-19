"""Untimed resident proof and edit controls for the public installation."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from benchmarks import cold, handshake, resident
from tools.rebuild import inventory


def exercise(prefix):
    host = prefix / "bin/lath"
    files = inventory(prefix)
    lock = json.loads((cold.ROOT / "docs/release/linux-build.json").read_bytes())
    for key in ("SHA256SUMS", "bin/lath"):
        if files[key]["sha256"] != lock["artifacts"][key]:
            raise ValueError(f"Changed distribution file {key}")
    plan = [("warm", -1), ("warm", 0), ("edit", 0), ("edit", 1)]
    last = -1
    with TemporaryDirectory() as temp, subprocess.Popen(
        [host, "serve", "--protocol", "2"], cwd=temp, env={"PATH": str(host.parent)},
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    ) as proc:
        try:
            for ident, (job, i) in enumerate(plan, 1):
                frame = dict(resident.request(job, i), id=ident)
                packet = resident.service.encode(frame).encode()
                with (Path(temp) / str(ident)).open("x+b") as out:
                    handshake.transmit(proc, packet, time.monotonic_ns(), out)
                    out.seek(0)
                    data = out.read()
                last = resident.validate(frame, data, last)
                print("Audited", job, i, frame["method"], cold.PROOF, flush=True)
                try:
                    resident.validate(frame, data, last)
                except ValueError as exc:
                    if "stale worker evidence" not in str(exc):
                        raise
                else:
                    raise ValueError("Replayed evidence was accepted")
            proc.stdin.close()
            cold.wait_for_exit(proc, time.monotonic_ns())
            if proc.wait() or proc.stdout.read(1) or proc.stderr.read(1):
                raise ValueError("Worker exit or extra output")
        except BaseException:
            proc.kill()
            raise
    if inventory(prefix) != files:
        raise ValueError("The installation was modified")
    print("Verified both edits and refused all four replayed responses. No performance result.")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve(strict=True))
