"""Check the two startup transcripts against an installed host without scoring."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from benchmarks import cold, handshake
from tools.rebuild import inventory


def exercise(prefix):
    host = prefix / "bin/lath"
    files = inventory(prefix)
    pins = json.loads((cold.ROOT / "docs/release/linux-build.json").read_bytes())["artifacts"]
    for key in ("SHA256SUMS", "bin/lath"):
        if files[key]["sha256"] != pins[key]:
            raise ValueError(f"Changed distribution file {key}")
    with TemporaryDirectory() as temp:
        base = Path(temp)
        path = base / cold.STRICT.name
        path.write_bytes(cold.STRICT.read_bytes())
        env = {"PATH": str(host.parent)}
        fresh = subprocess.run([host, "verify", path.name, "--json"], check=True,
                               cwd=base, env=env, stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=600)
        if fresh.stderr or cold.digest(path) != cold.SOURCE:
            raise ValueError("CLI diagnostics or changed input")
        reference = cold.validate(fresh.stdout)
        print("Cold CLI", reference["snapshot"], reference["proofSha256"], flush=True)
        packets = handshake.requests(path)
        row = {}
        with (base / "responses").open("x+b") as output:
            start = time.monotonic_ns()
            with subprocess.Popen([host, "serve", "--protocol", "2"], cwd=base, env=env,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE) as proc:
                try:
                    handshake.exchange(proc, packets, start, output, row)
                    cold.wait_for_exit(proc, start)
                    if proc.wait() or proc.stdout.read(1) or proc.stderr.read(1):
                        raise ValueError("Worker exit or extra output")
                except BaseException:
                    proc.kill()
                    raise
            output.seek(0)
            hello, answer = output.read().splitlines()
        handshake.capabilities(hello)
        if not 0 < row["handshakeNs"] <= row["firstNs"]:
            raise ValueError("Invalid startup clock order")
        if cold.validate(answer, identifier=2) != reference or cold.digest(path) != cold.SOURCE:
            raise ValueError("Worker and CLI verification differ")
        print("Worker endpoints match, request SHA-256", sha256(b"".join(packets)).hexdigest())
        for key in ("first", "second", "snapshot", "revisions", "diagnostics"):
            altered = json.loads(answer)
            if key in ("first", "second"):
                altered["result"][key]["result"]["declarations"] = []
            elif key == "diagnostics":
                altered[key] = [{}]
            elif key == "revisions":
                altered[key][path.name] = "0" * 64
            else:
                altered[key] = "0" * 64
            try:
                cold.validate(json.dumps(altered), identifier=2)
            except (ValueError, AssertionError, KeyError):
                print("Refused altered", key)
            else:
                raise ValueError(f"Accepted a change to {key}")
    if inventory(prefix) != files:
        raise ValueError("Startup checks changed the installation")
    print("Both startup transcripts checked. No performance result.")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve(strict=True))
