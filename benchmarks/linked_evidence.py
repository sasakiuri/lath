"""Compare public project edits with clean serial kernel evidence."""

from copy import deepcopy
from dataclasses import dataclass
from hashlib import sha256
import json

from benchmarks import project, project_evidence as evidence
from tests.qualification_modules import unique
from tests.qualification_toolchain import ToolchainTests


def check_lock(root, files, linked, host_pin, development_pin):
    # A lock belongs to the executable which created it. Independently check
    # every environment field against the installed profile, accounting for
    # exactly one expected difference in the development client.
    fields = dict(linked)
    snapshot = fields.pop("snapshot")
    if ("diagnostics" in fields or "revision" in fields or evidence.digest(fields) != snapshot
            or linked["version"] != 1 or linked["settingsSha256"] != evidence.digest(linked["settings"])
            or linked["artifacts"] != [dict(module=m["name"], sha256=evidence.digest(m))
                                       for m in linked["modules"]]
            or any(linked["revisions"][m["path"]] != m["revision"] for m in linked["modules"])):
        raise ValueError("Wrong native package receipt")
    environment = linked["lock"]["environment"]
    original = deepcopy(environment)
    if original["compiler"]["sha256"] != development_pin:
        raise ValueError("Wrong project probe")
    original["compiler"]["sha256"] = host_pin
    if evidence.digest(original) != project.ENVIRONMENT:
        raise ValueError("Changed locked proof environment")
    project.check_environment_lock(root, files, linked, evidence.digest(environment))


def header(row, mode, index, rows, modules, affected):
    if (set(row) != {"index", "mode", "linked", "elapsedNs", "reused", "invalidated"}
            or row["mode"] != mode or type(row["index"]) is not int or row["index"] != index
            or type(row["elapsedNs"]) is not int or row["elapsedNs"] <= 0):
        raise ValueError("Invalid project measurement header")
    linked = row["linked"]
    ids = [item.identifier for item in rows]
    if (linked["proofState"] != "unchecked" or linked["verified"] is not False
            or linked["complete"] is not True or "diagnostics" in linked or "revision" in linked
            or linked["order"] != [name for name, _ in modules]
            or [(m["name"], m["path"]) for m in linked["modules"]] != modules
            or [d["id"] for m in linked["modules"] for d in m["declarations"]] != ids
            or not ids or len(set(ids)) != len(ids)):
        raise ValueError("Changed linked inventory")
    reused, invalidated = [], []
    if mode == "resident" and index:
        if not affected or not affected.issubset({path for _, path in modules}):
            raise ValueError("Missing affected module")
        for item in rows:
            (invalidated if item.path in affected else reused).append(item.identifier)
    if row["reused"] != reused or row["invalidated"] != invalidated:
        raise ValueError("Incorrect reuse or invalidation")
    return set(reused)


def normalize(claim, last):
    """Remove only validated volatile fields, after the endpoint comparison."""
    proof = claim["proof"]
    for message in (proof["baseline"]["original"], proof["baseline"]["resolved"],
                    proof["first"], proof["second"]):
        current = message["request"].pop("id")
        clocks = message["result"].pop("timingsNs")
        if (type(current) is not int or not last < current < 2**64
                or set(clocks) != {"elaboration", "search", "audit"}
                or any(type(v) is not int or not 0 <= v < 2**64 for v in clocks.values())):
            raise ValueError("Bad worker identity or clock")
        last = current
    return last


@dataclass(frozen=True)
class State:
    linked: dict
    elapsed: int
    last: int
    receipts: dict
    semantic: str


def check(path, mode, index, rows, modules, originals, affected, previous=None):
    if (mode not in ("serial", "resident") or (mode == "serial" and index)
            or bool(index) != (previous is not None)):
        raise ValueError("Missing or unexpected prior check")
    last = previous.last if previous else 0
    receipts, signed = {}, {}
    test = ToolchainTests()
    with path.open("rb") as stream:
        opening = json.loads(stream.readline(), object_pairs_hook=unique)
        reused = header(opening, mode, index, rows, modules, affected)
        for i, row in enumerate(rows):
            raw = stream.readline()
            identity = sha256(raw).hexdigest()
            hit = row.identifier in reused
            if hit and identity != previous.receipts[row.identifier]:
                raise ValueError("Changed reused proof")
            claim = json.loads(raw, object_pairs_hook=unique)
            prior = 0 if hit else last
            endpoint, _ = evidence.check_claim(test, rows, i, claim, originals, prior)
            if normalize(claim, prior) != endpoint:
                raise ValueError("Wrong final exchange")
            if not hit:
                last = endpoint
            receipts[row.identifier] = identity
            signed[row.identifier] = evidence.digest(claim)
        if stream.readline() != b'{"end":' + str(index).encode() + b'}\n' or stream.read(1):
            raise ValueError("Wrong end of project response")
    return State(opening["linked"], opening["elapsedNs"], last, receipts, evidence.digest(signed))


def compare(edited, serial):
    if (edited.linked != serial.linked or edited.semantic != serial.semantic
            or edited.receipts.keys() != serial.receipts.keys() or not edited.receipts
            or any(serial.receipts[k] == v for k, v in edited.receipts.items())
            or edited.last == serial.last):
        raise ValueError("Clean project mismatch or replayed evidence")
