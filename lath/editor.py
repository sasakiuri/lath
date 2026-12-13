"""Revision-checked edits of one Lath calc line."""

import fcntl
import os
import stat
from pathlib import Path
from tempfile import NamedTemporaryFile

from .check import analyze, branches, candidates, natural_rules, revision
from .definitions import unfold
from .model import Document, ParseError
from .syntax import parse, parse_step
from .verify import audit_step, axiom_delta, verify


class Conflict(ValueError):
    pass


def locate(doc: Document, name: str, target: str) -> tuple[int, int]:
    matches = [
        (i, j)
        for i, t in enumerate(doc)
        if t.claim.name == name
        for j, step in enumerate(t.steps)
        if target in (f"s{j + 1}", f"line:{step.line}")
        or (target.startswith("?") and step.reason == target)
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
    result = {
        "revision": report["revision"],
        "declaration": name,
        **context,
        "diagnostics": [d for d in report["diagnostics"] if d["declaration"] == name],
        "obligations": report["obligations"],
        "definitions": report["definitions"],
    }
    if search:
        doc = unfold(doc)
        earlier = {
            t.claim.name: t.claim
            for k, t in enumerate(doc[:i])
            if report["declarations"][k]["localChecksPassed"]
        }
        claim = next(
            t.claim for _, start, t in branches(doc[i]) if start <= j < start + len(t.steps)
        )
        facts = dict(claim.assumptions)
        goal = doc[i].steps[j].goal
        natural = claim.domain == "ℕ"
        result["candidates"] = candidates(
            goal, list(context["variables"]), facts, {} if natural else earlier
        )
        if natural:
            results = [
                {
                    "reference": reason,
                    "type": str(goal),
                    "origin": "Lean.Init",
                    "verified": False,
                    "remaining": [],
                }
                for reason, conclusion in natural_rules(goal, facts).items()
                if goal == conclusion
            ]
            result["candidates"] = results + result["candidates"]
    return result


def replace_step(source: str, name: str, target: str, replacement: str) -> str:
    doc = parse(source)
    i, j = locate(doc, name, target)
    steps = doc[i].steps
    line = steps[j].line
    if len(replacement.splitlines()) != 1 or "\n" in replacement or "\r" in replacement:
        raise ParseError(line, replacement, "exactly one calc step")
    split = doc[i].split
    first = j == 0 or (split is not None and j == split.boundary)
    parse_step(replacement.strip(), None if first else steps[j - 1].goal.right, line)
    lines = source.split("\n")
    original = lines[line - 1]
    code = original.partition("--")[0]
    start = len(code) - len(code.lstrip())
    lines[line - 1] = original[:start] + replacement.strip() + original[len(code.rstrip()) :]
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


def edit(
    path: Path,
    name: str,
    target: str,
    replacement: str,
    *,
    expected: str | None = None,
    apply: bool = False,
    draft: bool = False,
) -> dict:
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
    step_audit = None
    if draft and after["statementPreserved"] and after["obligations"]:
        i, j = locate(parse(source), name, target)
        # Filling one hole must not move another hole or change its goal.
        pending = [
            h
            for h in before["obligations"]
            if not (h["declaration"] == name and h["step"] == f"s{j + 1}")
        ]
        only_holes = all(
            d["code"] in ("proof.hole", "proof.incomplete_dependency") for d in after["diagnostics"]
        )
        if pending == after["obligations"] and only_holes:
            step_audit = audit_step(changed, after, i, j)
    written = apply and (after["verified"] or (step_audit is not None and step_audit["verified"]))
    if written:
        _write_if_current(path, source, changed)
    return {
        "before": before,
        "after": after,
        "impacted": sorted(impacted),
        "axiomDelta": axiom_delta(before, after),
        "stepAudit": step_audit,
        "applied": written,
        "verified": after["verified"],
    }
