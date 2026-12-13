"""Revision-checked edits of one Lath calc line."""

import fcntl
import os
import stat
from pathlib import Path
from tempfile import NamedTemporaryFile

from .check import analyze, candidates, revision
from .model import Document, ParseError
from .syntax import parse, parse_step
from .verify import verify


class Conflict(ValueError):
    pass


def locate(doc: Document, name: str, target: str) -> tuple[int, int]:
    matches = [
        (i, j) for i, t in enumerate(doc) if t.claim.name == name
        for j, step in enumerate(t.steps)
        if target == f"s{j+1}" or (target.startswith("?") and step.reason == target)
    ]
    if len(matches) != 1:
        raise ValueError(f"expected one step named {name}.{target}, found {len(matches)}")
    return matches[0]


def inspect_step(source: str, name: str, target: str, *, search: bool = False) -> dict:
    doc = parse(source)
    i, j = locate(doc, name, target)
    report = analyze(doc, source)
    decl = report["declarations"][i]
    context = decl["steps"][j]
    result = {"revision": report["revision"], "declaration": name, **context,
              "diagnostics": [d for d in report["diagnostics"] if d["declaration"] == name],
              "obligations": report["obligations"]}
    if search:
        earlier = {t.claim.name: t.claim for k, t in enumerate(doc[:i])
                   if report["declarations"][k]["localChecksPassed"]}
        result["candidates"] = candidates(doc[i].steps[j].goal, list(context["variables"]),
                                          dict(doc[i].claim.assumptions), earlier)
    return result


def replace_step(source: str, name: str, target: str, replacement: str) -> str:
    doc = parse(source)
    i, j = locate(doc, name, target)
    steps = doc[i].steps
    line = steps[j].line
    if len(replacement.splitlines()) != 1 or "\n" in replacement or "\r" in replacement:
        raise ParseError(line, replacement, "exactly one calc step")
    parse_step(replacement.strip(), steps[j-1].goal.right if j else None, line)
    lines = source.split("\n")
    original = lines[line-1]
    code = original.partition("--")[0]
    start = len(code) - len(code.lstrip())
    lines[line-1] = original[:start] + replacement.strip() + original[len(code.rstrip()):]
    return "\n".join(lines)


def _write_if_current(path: Path, old: str, new: str):
    # Coordinate concurrent Lath writers across inode replacement. Re-read
    # under the lock after the potentially long Lean verification.
    directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        if path.is_symlink() or path.read_bytes() != old.encode():
            raise Conflict("file changed during verification or is a symlink")
        mode = stat.S_IMODE(path.stat().st_mode)
        with NamedTemporaryFile(dir=path.parent, delete=False) as temp:
            try:
                temp.write(new.encode())
                temp.close()
                os.chmod(temp.name, mode)
                os.replace(temp.name, path)
            finally:
                Path(temp.name).unlink(missing_ok=True)
    finally:
        os.close(directory)


def edit(path: Path, name: str, target: str, replacement: str, *,
         expected: str | None = None, apply: bool = False) -> dict:
    source = path.read_bytes().decode()
    if (apply or expected is not None) and expected != revision(source):
        raise Conflict("stale revision, inspect the step again")
    changed = replace_step(source, name, target, replacement)
    before = verify(source)
    after = verify(changed, against=source)
    impacted = {name}
    for decl in after["declarations"]:
        if impacted.intersection(decl["dependencies"]):
            impacted.add(decl["name"])
    old, new = before["lean"].get("axioms"), after["lean"].get("axioms")
    delta = None
    if old is not None and new is not None:
        delta = {key: {"added": sorted(set(new[key]) - set(old[key])),
                       "removed": sorted(set(old[key]) - set(new[key]))} for key in new}
    written = apply and after["verified"]
    if written:
        _write_if_current(path, source, changed)
    return {"before": before, "after": after, "impacted": sorted(impacted),
            "axiomDelta": delta, "applied": written, "verified": after["verified"]}
