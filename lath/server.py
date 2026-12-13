"""Local, sequential agent API over source strings. No filesystem operations."""

import json

from .backend import PROTOCOL, BackendError, LeanWorker, _unique
from .check import revision
from .editor import inspect_step, replace_step
from .mir import export
from .model import ParseError
from .rules import DEFAULT_BUDGET, Budget
from .syntax import parse
from .verify import axiom_delta, roundtrip, verify

_FIELDS = {
    "capabilities": set(),
    "ir": {"source", "budget", "lean"},
    "inspect": {"source", "budget", "declaration", "step"},
    "search": {"source", "budget", "declaration", "step"},
    "try": {"source", "budget", "declaration", "step", "replacement", "revision"},
    "verify": {"source", "budget", "lean", "against", "baselineLean", "expand", "search"},
    "roundtrip": {"source", "budget", "lean"},
}


def dispatch(worker: LeanWorker, method: str, params: dict) -> dict:
    if not isinstance(method, str) or method not in _FIELDS:
        raise BackendError("method_not_found", "Unsupported Lath request")
    if not isinstance(params, dict) or params.keys() - _FIELDS[method]:
        raise ValueError("Unexpected parameters")
    if method == "capabilities":
        return {"methods": list(_FIELDS), "lean": worker.request("capabilities", {})}
    budget = Budget(params.get("budget", DEFAULT_BUDGET)).limit
    for key in params.keys() - {"budget", "search"}:
        typ = bool if key in ("lean", "baselineLean") else str
        if not isinstance(params[key], typ):
            raise TypeError(f"Expected {typ.__name__} for {key}")
    source = params["source"]
    lean = params.get("lean", False)
    if method == "ir":
        return export(parse(source, lean=lean), source, budget=budget)
    if method in ("inspect", "search"):
        return inspect_step(
            source, params["declaration"], params["step"], budget=budget, search=method == "search"
        )
    if method == "roundtrip":
        return roundtrip(source, lean=lean, backend=worker, budget=budget)
    if method == "try":
        if params["revision"] != revision(source):
            raise BackendError("edit.conflict", "The supplied revision is stale.")
        changed = replace_step(source, params["declaration"], params["step"], params["replacement"])
        before = verify(source, backend=worker, budget=budget)
        after = verify(changed, against=source, backend=worker, budget=budget)
        return {
            "before": before,
            "after": after,
            "source": changed,
            "applied": False,
            "axiomDelta": axiom_delta(before, after),
            "verified": after["verified"],
        }
    search = params.get("search", [])
    if not isinstance(search, list) or not all(isinstance(n, str) for n in search):
        raise ValueError("Expected an array of declaration names")
    baseline = params.get("against")
    baseline_lean = params.get("baselineLean", lean)
    result = verify(
        source,
        against=baseline,
        lean=lean,
        baseline_lean=baseline_lean,
        expand=params.get("expand"),
        search=tuple(search),
        budget=budget,
        backend=worker,
    )
    if baseline is not None:
        initial = verify(baseline, lean=baseline_lean, budget=budget, backend=worker)
        result["axiomDelta"] = axiom_delta(initial, result)
    return result


def respond(worker: LeanWorker, line: str) -> dict:
    envelope = {"version": PROTOCOL, "id": None}
    try:
        request = json.loads(line, object_pairs_hook=_unique)
        if not isinstance(request, dict) or type(request.get("id")) is not int:
            raise BackendError("invalid_request", "Expected a request with an integer id")
        envelope["id"] = request["id"]
        if type(request.get("version")) is not int or request["version"] != PROTOCOL:
            raise BackendError("unsupported_version", "Expected protocol version 1")
        if request.keys() - {"version", "id", "method", "params"}:
            raise BackendError("invalid_request", "Unexpected request fields")
        result = dispatch(worker, request["method"], request.get("params", {}))
        return {**envelope, "result": result}
    except ParseError as error:
        detail = {
            "code": "syntax.unsupported",
            "message": str(error),
            "source": {"line": error.line, "text": error.text},
            "expected": error.expected,
        }
    except BackendError as error:
        detail = {"code": error.code, "message": str(error)}
    except json.JSONDecodeError:
        detail = {"code": "parse_error", "message": "Invalid JSON"}
    except (KeyError, ValueError, TypeError, RecursionError) as error:
        detail = {"code": "invalid_params", "message": str(error)}
    return {**envelope, "error": detail}


def serve(lines, output, *, timeout=90) -> int:
    with LeanWorker(timeout=timeout) as worker:
        for line in lines:
            reply = respond(worker, line)
            print(json.dumps(reply, ensure_ascii=True), file=output, flush=True)
    return 0
