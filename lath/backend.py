"""Versioned transport for one isolated, reusable Lean process per session."""

import json
import os
import re
import secrets
import signal
import subprocess
import tempfile
from copy import deepcopy
from pathlib import Path
from queue import Empty, Queue
from threading import Lock, Thread

ROOT = Path(__file__).resolve().parents[1]
COMMAND = ("lake", "env", "lean", "--run", "backends/lean/Main.lean")
PROTOCOL = 1  # Editor and agent API, independent of the Lean wire protocol.
WORKER_PROTOCOL = 2
IMPORTS = ["Mathlib.Data.Real.Basic"]
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
FEATURES = {"collectAxioms", "typeExpr", "bodyExpr", "expand", "search", "instances"}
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


def _invalid_number(_):
    raise ValueError("Lean protocol numbers must be integers")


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
        # Sequence numbers disambiguate stale frames within a session. Start
        # each session in a fresh range so a restarted worker cannot replay
        # the previous session's first successful response.
        self._sequence = secrets.randbits(128)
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
        request = {
            "version": WORKER_PROTOCOL,
            "id": self._sequence,
            "method": method,
            "params": params,
        }
        output = Queue(maxsize=1)
        data = (json.dumps(request, ensure_ascii=False, allow_nan=False) + "\n").encode()
        if len(data) > MAX_RESPONSE:
            raise BackendError("invalid_frame", "Oversize Lean request.")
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
        message = json.loads(
            line.decode("utf-8"),
            object_pairs_hook=_unique,
            parse_constant=_invalid_number,
            parse_float=_invalid_number,
        )
        if (
            not isinstance(message, dict)
            or type(message.get("version")) is not int
            or message["version"] != WORKER_PROTOCOL
            or type(message.get("id")) is not int
            or message["id"] != self._sequence
            or len(message) != 3
            or ("error" in message) == ("result" in message)
        ):
            raise BackendError("invalid_envelope", "Mismatched Lean response.")
        if "error" in message:
            error = message["error"]
            if (
                not isinstance(error, dict)
                or set(error) != {"code", "message"}
                or not _text(error["code"])
                or not _text(error["message"])
            ):
                raise BackendError("invalid_error", "Malformed Lean error.")
            raise BackendError(error["code"], error["message"])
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
                        set(info) != {
                            "leanVersion", "trustLevel", "imports", "methods", "features", "timingsNs"
                        }
                        or info["leanVersion"] != expected
                        or type(info.get("trustLevel")) is not int
                        or info["trustLevel"] != 0
                        or info.get("imports") != IMPORTS
                        or info.get("methods") != ["capabilities", "verify"]
                        or not _names(info.get("features"))
                        or set(info["features"]) != FEATURES
                        or not _times(info.get("timingsNs"), {"imports"})
                    ):
                        raise BackendError("version_mismatch", "Incompatible Lean worker.")
                    self._info = info
                if method == "capabilities":
                    if params != {}:
                        raise BackendError("invalid_params", "Expected empty capabilities params.")
                    return deepcopy(self._info)
                if method != "verify":
                    raise BackendError("method_not_found", "Unknown Lean method.")
                result = self._call(method, params)
                validated = checked_result(
                    result, params.get("names"), params.get("expand", []), ALLOWED,
                    search=params.get("search", []), budget=params.get("budget", 32),
                )
                if validated is not result:
                    raise BackendError("invalid_result", validated["message"])
                return result
            except (OSError, ValueError, TypeError, RecursionError) as exc:
                self.cancel()
                self.close()
                raise BackendError("transport", str(exc)) from exc
            except BaseException:
                self.cancel()
                self.close()
                raise


def _string(value):
    # The JSON decoder accepts unpaired UTF-16 escapes even on a UTF-8 wire.
    return isinstance(value, str) and not re.search(r"[\x00\ud800-\udfff]", value)


def _text(value):
    return _string(value) and bool(value.strip())


def _names(values):
    return (
        isinstance(values, list)
        and all(_text(v) for v in values)
        and len(set(values)) == len(values)
    )


def _times(times, fields):
    return (
        isinstance(times, dict)
        and set(times) == fields
        and all(type(value) is int and value >= 0 for value in times.values())
    )


def _valid_level(level, parameters):
    pending = [level]
    while pending:
        item = pending.pop()
        if item == "zero":
            continue
        if not isinstance(item, dict) or len(item) != 1:
            return False
        kind, value = next(iter(item.items()))
        if kind == "succ":
            pending.append(value)
        elif kind in ("max", "imax") and isinstance(value, list) and len(value) == 2:
            pending.extend(value)
        elif kind != "param" or not _text(value) or value not in parameters:
            return False
    return True


_INSTANCE = "Lean.BinderInfo.instImplicit"
_BINDERS = (
    _INSTANCE,
    "Lean.BinderInfo.default",
    "Lean.BinderInfo.implicit",
    "Lean.BinderInfo.strictImplicit",
)


def _valid_graph(graph, parameters, instances, dependencies):
    """Check a closed, postordered DAG in linear space without expanding shared terms."""
    if (
        not isinstance(graph, dict)
        or set(graph) != {"root", "nodes"}
        or not isinstance(graph["nodes"], list)
        or not graph["nodes"]
        or type(graph["root"]) is not int
        or graph["root"] != len(graph["nodes"]) - 1
        or not isinstance(instances, list)
        or any(type(i) is not int for i in instances)
    ):
        return False
    # needed[i] is the least enclosing binder count required by node i.
    # Every non-root must be used and edges must point strictly backwards.
    needed = []
    used = set()
    selected = []

    def refs(*indices):
        if any(type(i) is not int or not 0 <= i < len(needed) for i in indices):
            return False
        used.update(indices)
        return True

    for index, node in enumerate(graph["nodes"]):
        count = 0
        match node:
            case {"kind": "bvar", "index": i} if len(node) == 2:
                if type(i) is not int or i < 0:
                    return False
                count = i + 1
            case {"kind": "sort", "level": level} if len(node) == 2:
                if not _valid_level(level, parameters):
                    return False
            case {"kind": "const", "name": name, "levels": list(levels)} if len(node) == 3:
                if not _text(name) or any(not _valid_level(v, parameters) for v in levels):
                    return False
                dependencies.add(name)
            case {
                "kind": "app", "function": fn, "argument": arg, "binderInfo": bi,
            } if len(node) == 4:
                if not refs(fn, arg) or bi not in _BINDERS:
                    return False
                if bi == _INSTANCE:
                    selected.append(index)
                count = max(needed[fn], needed[arg])
            case {
                "kind": "lambda" | "forall", "name": str(), "binderInfo": bi,
                "domain": domain, "body": body,
            } if len(node) == 5:
                if not _string(node["name"]) or not refs(domain, body) or bi not in _BINDERS:
                    return False
                count = max(needed[domain], needed[body] - 1)
            case {
                "kind": "let", "name": str(), "type": tp, "value": value,
                "body": body, "nonDependent": bool(),
            } if len(node) == 6:
                if not _string(node["name"]) or not refs(tp, value, body):
                    return False
                count = max(needed[tp], needed[value], needed[body] - 1)
            case {"kind": "nat", "value": str(value)} if len(node) == 2:
                if not re.fullmatch(r"0|[1-9][0-9]*", value):
                    return False
            case {"kind": "string", "value": value} if len(node) == 2:
                if not _string(value):
                    return False
            case {"kind": "proj", "name": name, "index": i, "structure": obj} if len(node) == 4:
                if not _text(name) or type(i) is not int or i < 0 or not refs(obj):
                    return False
                count = needed[obj]
            case _:
                # Free variables and unresolved metavariables cannot occur
                # in a closed declaration, including its proof or value.
                return False
        needed.append(count)
    return needed[-1] == 0 and len(used) == graph["root"] and selected == instances


def _valid_declaration(entry, name, *, auxiliary=False):
    fields = {
        "name", "kind", "type", "typeExpr", "bodyExpr", "imports", "instances",
        "dependencies", "levelParams", "axioms",
    }
    if auxiliary:
        fields.add("owner")
    if (
        not isinstance(entry, dict)
        or set(entry) != fields
        or entry.get("name") != name
        or entry.get("kind") not in ("def", "theorem")
        or not _text(entry.get("type"))
        or entry.get("imports") != IMPORTS
        or not _names(entry.get("levelParams"))
        or not _names(entry.get("axioms"))
        or entry["axioms"] != sorted(entry["axioms"])
        or not isinstance(entry.get("instances"), dict)
        or set(entry["instances"]) != {"typeExpr", "bodyExpr"}
    ):
        return False
    dependencies = set()
    for field in ("typeExpr", "bodyExpr"):
        if not _valid_graph(
            entry.get(field), entry["levelParams"], entry["instances"][field], dependencies
        ):
            return False
    return (
        sorted(dependencies) == entry.get("dependencies")
        and "sorryAx" not in dependencies
        and dependencies.intersection(ALLOWED).issubset(entry["axioms"])
    )


def _valid_audit(result, names, allowed):
    declarations = result.get("declarations")
    auxiliaries = result.get("auxiliaries")
    proofs = result.get("auxiliaryEvidence")
    if (
        not names
        or not _names(names)
        or not isinstance(declarations, list)
        or len(declarations) != len(names)
        or not _names(auxiliaries)
        or auxiliaries != sorted(auxiliaries)
        or set(auxiliaries).intersection(names)
        or not isinstance(proofs, list)
        or len(proofs) != len(auxiliaries)
    ):
        return False
    by_name = dict(zip(names, declarations))
    for name, entry in by_name.items():
        if not _valid_declaration(entry, name):
            return False
        # Missing both auxiliary inventories must not conceal a lifted proof.
        if any(
            dep.startswith(name + "._proof_") and dep not in auxiliaries
            for dep in entry["dependencies"]
        ):
            return False
    for name, proof in zip(auxiliaries, proofs):
        if not _valid_declaration(proof, name, auxiliary=True) or proof["kind"] != "theorem":
            return False
        owner = proof.get("owner")
        if (
            not _text(owner)
            or owner not in by_name
            or not re.fullmatch(re.escape(owner) + r"\._proof_[0-9]+", name)
            or name not in by_name[owner]["dependencies"]
            or not set(proof["axioms"]).issubset(by_name[owner]["axioms"])
        ):
            return False
    used = {name: entry["axioms"] for name, entry in by_name.items()}
    extra = {name: sorted(set(values) - allowed) for name, values in used.items()}
    return (
        result.get("axioms") == used
        and result.get("unapproved") == extra
        and (result["status"] == "audit_failed" or not any(extra.values()))
    )


def _candidate(hit):
    if (
        not isinstance(hit, dict)
        or set(hit) != {"lemma", "type", "remaining", "term", "metaChecked", "verified"}
        or hit["verified"] is not False
        or not _text(hit["lemma"])
        or not _text(hit["type"])
        or not isinstance(hit["remaining"], list)
        or not all(map(_text, hit["remaining"]))
    ):
        return False
    if hit["remaining"]:
        return hit["metaChecked"] is False and hit["term"] is None
    return hit["metaChecked"] is True and _text(hit["term"])


def _valid_search(records, search, budget):
    if not isinstance(records, dict) or set(records) != set(search):
        return False
    for name, record in records.items():
        if (
            not isinstance(record, dict)
            or set(record) != {
                "declaration", "target", "budget", "work", "context", "candidates", "status"
            }
            or record["declaration"] != name
            or type(record["budget"]) is not int
            or record["budget"] != budget
            or type(record["work"]) is not int
            or not 0 <= record["work"] <= budget
            or not isinstance(record["context"], list)
            or not all(
                isinstance(binder, dict) and set(binder) == {"name", "type"}
                and _text(binder["name"]) and _text(binder["type"])
                for binder in record["context"]
            )
            or not isinstance(record["candidates"], list)
            or len(record["candidates"]) > record["work"]
            or not all(map(_candidate, record["candidates"]))
        ):
            return False
        if record["status"] == "not_theorem":
            if record["target"] is not None or record["work"] or record["context"]:
                return False
        elif (
            not _text(record["target"])
            or record["status"] not in ("found", "budget_exhausted", "partial", "unresolved")
            or (record["status"] == "found") != any(h["metaChecked"] for h in record["candidates"])
        ):
            return False
    return True


def checked_result(result, names, expand, allowed, *, search=(), budget=32):
    """Return the original object only when all required v2 records agree."""
    failure = {"status": "audit_failed", "message": "Incomplete structured Lean evidence."}
    if not isinstance(result, dict):
        return failure
    status = result.get("status")
    diagnostics = result.get("diagnostics")
    if not isinstance(diagnostics, list) or any(
        not isinstance(d, dict)
        or set(d) != {"severity", "message", "line", "column"}
        or d.get("severity") not in ("warning", "information", "error")
        or not _text(d.get("message"))
        or any(type(d.get(key)) is not int or d[key] < 1 for key in ("line", "column"))
        for d in diagnostics
    ):
        return failure
    if status in ("rejected", "audit_failed") and "axioms" not in result:
        if diagnostics and set(result) <= {"status", "diagnostics", "timingsNs", "auxiliaries"}:
            return result
        return failure
    expansions = result.get("expansions")
    if (
        set(result) != {
            "status", "diagnostics", "declarations", "auxiliaries", "auxiliaryEvidence",
            "timingsNs", "axioms", "unapproved", "expansions", "search",
        }
        or status not in ("accepted", "audit_failed")
        or (status == "accepted" and any(d["severity"] == "error" for d in diagnostics))
        or not _times(result.get("timingsNs"), {"audit", "elaboration", "search"})
        or not _valid_audit(result, names, allowed)
        or not _valid_search(result.get("search"), search, budget)
        or not isinstance(expansions, dict)
        or set(expansions) != set(expand)
        or not all(_text(t) and "⋯" not in t for t in expansions.values())
    ):
        return failure
    return result
