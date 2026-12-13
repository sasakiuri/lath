"""Versioned transport for one isolated, reusable Lean process per session."""

import json
import os
import signal
import subprocess
import tempfile
from pathlib import Path
from queue import Empty, Queue
from threading import Lock, Thread

ROOT = Path(__file__).resolve().parents[1]
COMMAND = ("lake", "env", "lean", "--run", "backends/lean/Main.lean")
PROTOCOL = 1
MAX_RESPONSE = 32 * 1024 * 1024


class BackendError(Exception):
    def __init__(self, code: str, message: str):
        super().__init__(message)
        self.code = code


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def _exchange(proc, data, output):
    try:
        proc.stdin.write(data)
        proc.stdin.flush()
        output.put(proc.stdout.readline(MAX_RESPONSE + 1))
    except (OSError, ValueError) as exc:
        output.put(exc)


class LeanWorker:
    """Single-flight JSON Lines client. A failed exchange invalidates the session."""

    def __init__(self, *, timeout: float = 90, command=COMMAND):
        if not 0 < timeout <= 3600:
            raise ValueError("timeout must be positive and at most 3600 seconds")
        self.timeout = timeout
        self._command = command
        self._proc = None
        self._stderr = None
        self._lock = Lock()
        self._sequence = 0
        self._info = None
        self._closed = False

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def _start(self):
        if self._closed:
            raise BackendError("closed", "The Lean session has ended.")
        if self._proc is None:
            self._stderr = tempfile.TemporaryFile()  # noqa: SIM115 - closed with the session
            self._proc = subprocess.Popen(
                self._command,
                cwd=ROOT,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=self._stderr,
                start_new_session=os.name == "posix",
            )

    def cancel(self):
        """Abort the in-flight request and its worker. Never reuse a late reply."""
        proc = self._proc
        self._closed = True
        if proc is not None:
            try:
                if os.name == "posix":
                    os.killpg(proc.pid, signal.SIGKILL)
                else:
                    proc.kill()
            except ProcessLookupError:
                pass

    def close(self):
        self._closed = True
        proc = self._proc
        if proc is not None:
            try:
                proc.stdin.close()
                proc.wait(timeout=2)
            except (OSError, subprocess.TimeoutExpired):
                self.cancel()
                proc.wait()
            proc.stdout.close()
            self._proc = None
        if self._stderr is not None:
            self._stderr.close()
            self._stderr = None

    def _call(self, method, params):
        self._start()
        self._sequence += 1
        request = {"version": PROTOCOL, "id": self._sequence, "method": method, "params": params}
        output = Queue(maxsize=1)
        data = (json.dumps(request, ensure_ascii=False) + "\n").encode()
        thread = Thread(target=_exchange, args=(self._proc, data, output), daemon=True)
        thread.start()
        try:
            line = output.get(timeout=self.timeout)
        except Empty as exc:
            self.cancel()
            thread.join(timeout=2)
            raise BackendError("timeout", "Lean exceeded the request deadline.") from exc
        if self._closed:
            raise BackendError("cancelled", "The request was cancelled.")
        if isinstance(line, Exception) or not line:
            self._stderr.seek(0)
            detail = self._stderr.read(2048).decode(errors="replace")
            raise BackendError("disconnected", detail or "Lean closed its output.")
        if len(line) > MAX_RESPONSE or not line.endswith(b"\n"):
            raise BackendError("invalid_frame", "Oversize or incomplete Lean reply.")
        message = json.loads(line, object_pairs_hook=_unique)
        if (
            not isinstance(message, dict)
            or type(message.get("version")) is not int
            or message["version"] != PROTOCOL
            or type(message.get("id")) is not int
            or message["id"] != self._sequence
            or ("error" in message) == ("result" in message)
        ):
            raise BackendError("invalid_envelope", "Mismatched Lean response.")
        if "error" in message:
            error = message["error"]
            if not isinstance(error, dict):
                raise BackendError("invalid_error", "Malformed Lean error.")
            raise BackendError(str(error.get("code", "backend")), str(error.get("message")))
        if not isinstance(message["result"], dict):
            raise BackendError("invalid_result", "Malformed Lean result.")
        return message["result"]

    def request(self, method: str, params: dict) -> dict:
        """Low-level interface for trusted compiler output, never untrusted Lean."""
        with self._lock:
            try:
                if self._closed:
                    raise BackendError("closed", "The Lean session has ended.")
                if self._info is None:
                    info = self._call("capabilities", {})
                    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
                    if (
                        info.get("leanVersion") != expected
                        or info.get("trustLevel") != 0
                        or info.get("imports") != ["Mathlib.Data.Real.Basic"]
                        or "verify" not in info.get("methods", [])
                    ):
                        raise BackendError("version_mismatch", "Incompatible Lean worker.")
                    self._info = info
                if method == "capabilities":
                    return dict(self._info)
                return self._call(method, params)
            except (OSError, ValueError, TypeError, RecursionError) as exc:
                self.cancel()
                self.close()
                raise BackendError("transport", str(exc)) from exc
            except BaseException:
                self.cancel()
                self.close()
                raise


def _has_root(graph):
    if not isinstance(graph, dict) or not isinstance(graph.get("nodes"), list):
        return False
    root = graph.get("root")
    return (
        type(root) is int
        and 0 <= root < len(graph["nodes"])
        and all(
            isinstance(node, dict) and isinstance(node.get("kind"), str) for node in graph["nodes"]
        )
    )


def checked_result(result: dict, names: list[str], expand: list[str], allowed: frozenset) -> dict:
    """Fail closed on partial results independently of the worker's status."""
    if result.get("status") in ("rejected", "audit_failed"):
        return result
    axioms = result.get("axioms")
    declarations = result.get("declarations")
    expansions = result.get("expansions", {})
    diagnostics = result.get("diagnostics")
    if (
        result.get("status") != "accepted"
        or not isinstance(axioms, dict)
        or set(axioms) != set(names)
        or not all(
            isinstance(a, list) and all(isinstance(x, str) and x for x in a)
            for a in axioms.values()
        )
        or not isinstance(declarations, list)
        or not all(
            isinstance(d, dict)
            and isinstance(d.get("type"), str)
            and d["type"]
            and isinstance(d.get("levelParams"), list)
            and isinstance(d.get("dependencies"), list)
            for d in declarations
        )
        or [d.get("name") for d in declarations] != names
        or any(
            not _has_root(d.get("typeExpr"))
            or (d["name"] in expand and not _has_root(d.get("bodyExpr")))
            for d in declarations
        )
        or not isinstance(diagnostics, list)
        or any(
            not isinstance(d, dict) or d.get("severity") not in ("warning", "information")
            for d in diagnostics
        )
        or not isinstance(expansions, dict)
        or set(expansions) != set(expand)
        or not all(isinstance(t, str) and t.strip() and "⋯" not in t for t in expansions.values())
    ):
        return {"status": "audit_failed", "message": "Incomplete structured Lean evidence."}
    return {
        **result,
        "axioms": {name: sorted(values) for name, values in axioms.items()},
        "unapproved": {name: sorted(set(values) - allowed) for name, values in axioms.items()},
    }
