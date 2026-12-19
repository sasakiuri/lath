"""One pinned public capability exchange followed by one complete verification."""

import json
import os
import select
import subprocess
import time

from tests import qualification_service as service, qualification_toolchain as commands
from tests.qualification_modules import unique


METHODS = ("check", "audit", "ci", "doc", "prove", "import", "export", "capabilities", "ir",
           "inspect", "search", "explain", "lint", "test", "format", "try", "verify", "compare",
           "roundtrip")
FEATURES = ("bodyExpr", "collectAxioms", "expand", "instances", "search", "typeExpr")
MAX_FRAME = 32 * 1024 * 1024


def requests(source):
    return (
        service.encode(service.frame("capabilities", {}, identifier=1)).encode(),
        service.encode(service.frame("verify", {"unit": source.name,
                                                "source": source.read_bytes().decode()},
                                     identifier=2)).encode(),
    )


def capabilities(line):
    reply = json.loads(line, object_pairs_hook=unique)
    commands.ToolchainTests().envelope(reply, "capabilities", 0, ident=1)
    if (type(reply["id"]) is not int or reply["diagnostics"] or reply["snapshot"] is not None
            or reply["error"] is not None):
        raise ValueError("Invalid worker handshake")
    result = reply["result"]
    if set(result) != {"methods", "lean"} or tuple(result["methods"]) != METHODS:
        raise ValueError("Unexpected service methods")
    return validate_backend(result["lean"])


def validate_backend(backend):
    if (set(backend) != {"leanVersion", "trustLevel", "imports", "features", "methods", "timingsNs"}
            or backend["leanVersion"] != "4.19.0" or type(backend["trustLevel"]) is not int
            or backend["trustLevel"] != 0 or backend["imports"] != ["Mathlib.Data.Real.Basic"]
            or backend["methods"] != ["capabilities", "verify"]
            or sorted(backend["features"]) != sorted(FEATURES)):
        raise ValueError("Unexpected Lean capabilities")
    timings = backend["timingsNs"]
    if set(timings) != {"imports"} or type(timings["imports"]) is not int or timings["imports"] < 0:
        raise ValueError("Invalid import timing")
    return timings["imports"]


def transmit(proc, packet, start, output):
    """Stop the clock only after receiving a complete transport frame."""
    events = select.poll()
    events.register(proc.stdout, select.POLLIN)
    if len(packet) > select.PIPE_BUF or os.write(proc.stdin.fileno(), packet) != len(packet):
        raise ValueError("Incomplete public request")
    size = 0
    while True:
        remaining = 600_000_000_000 - (time.monotonic_ns() - start)
        if remaining <= 0 or not events.poll((remaining + 999_999) // 1_000_000):
            raise subprocess.TimeoutExpired(proc.args, 600)
        block = os.read(proc.stdout.fileno(), 65536)
        if not block:
            raise ValueError("Truncated worker response")
        size += len(block)
        output.write(block)
        if size > MAX_FRAME or b"\n" in block[:-1]:
            raise ValueError("Malformed or oversized worker response")
        if block.endswith(b"\n"):
            return time.monotonic_ns() - start


def exchange(proc, packets, start, output, row):
    """Timestamp complete response lines before parsing. Include all transport costs."""
    try:
        for label, packet in zip(("handshakeNs", "firstNs"), packets, strict=True):
            row[label] = transmit(proc, packet, start, output)
    finally:
        proc.stdin.close()
