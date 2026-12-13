"""Private fault injector for Rust unit tests. Never claims a kernel pass."""

import json
import sys
import time

fault = sys.argv[1]


def emit(frame):
    print(json.dumps(frame), flush=True)


hello = json.loads(input())
assert hello["version"] == 2 and hello["method"] == "capabilities"
info = {
    "methods": ["capabilities", "verify"],
    "features": ["collectAxioms", "typeExpr", "bodyExpr", "instances", "expand", "search"],
    "leanVersion": "4.19.0",
    "trustLevel": 0,
    "imports": ["Mathlib.Data.Real.Basic"],
    "timingsNs": {"imports": 1},
}
if fault == "capabilities":
    info["verified"] = True
emit({"version": 2, "id": hello["id"], "result": info})
if fault == "capabilities":
    sys.exit(0)
request = json.loads(input())
assert request["id"] == hello["id"] + 1
assert request["version"] == 2 and request["method"] == "verify"
name, = request["params"]["names"]
diagnostic = {"severity": "error", "line": 1, "column": 1, "message": name}
result = {"status": "rejected", "diagnostics": [diagnostic]}
frame = {"version": 2, "id": request["id"], "result": result}
if fault == "malformed":
    print("{")
elif fault == "truncated":
    print(json.dumps(frame), end="")
elif fault == "truncated_json":
    print(json.dumps(frame)[:-1])
elif fault == "duplicate":
    print('{"id":0,' + json.dumps(frame)[1:])
elif fault == "duplicate_nested":
    print(json.dumps(frame).replace('"line":', r'"l\u0069ne":1, "line":'))
elif fault == "unknown":
    result["verified"] = True
    emit(frame)
elif fault == "nan":
    result["status"] = float("nan")
    emit(frame)
elif fault == "invalid_unicode":
    diagnostic["message"] = chr(0xD800)
    emit(frame)
elif fault == "stale":
    emit({**frame, "id": hello["id"]})
elif fault == "version":
    emit({**frame, "version": 1})
elif fault == "incomplete":
    emit({**frame, "result": {"status": "accepted", "declarations": []}})
elif fault == "died":
    sys.exit(1)
elif fault == "hang":
    time.sleep(30)
elif fault == "oversize":
    sys.stdout.buffer.write(b" " * (32 * 1024 * 1024) + b"\n")
elif fault == "replay":
    emit(frame)
    second = json.loads(input())
    assert second["id"] == request["id"] + 1
    emit(frame)  # previous request, complete but stale
else:
    raise AssertionError("unknown test fault")
