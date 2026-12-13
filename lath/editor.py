"""Revision-checked edits of one Lath calculation line."""

import os
import stat
from pathlib import Path
from tempfile import NamedTemporaryFile

from .backend import LeanWorker
from .check import analyze, branches, revision
from .definitions import unfold
from .inference import search as find_proof
from .model import Document, ParseError
from .rules import DEFAULT_BUDGET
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


def inspect_step(
    source: str, name: str, target: str, *, search: bool = False, budget: int = DEFAULT_BUDGET
) -> dict:
    doc = parse(source)
    i, j = locate(doc, name, target)
    report = analyze(doc, source, budget=budget)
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
    if search and "completion" not in context:
        # Automatic steps already used their search budget during analysis.
        doc = unfold(doc)
        earlier = {
            t.claim.name: t.claim
            for k, t in enumerate(doc[:i])
            if report["declarations"][k]["localChecksPassed"]
        }
        claim = next(
            t.claim for _, start, t in branches(doc[i]) if start <= j < start + len(t.steps)
        )
        step = doc[i].steps[j]
        result["completion"] = find_proof(
            step.goal,
            claim.domain,
            list(context["variables"]),
            dict(claim.assumptions),
            earlier,
            limit=budget,
            premise=step.premise,
        )
    if search:
        result["candidates"] = result["completion"]["candidates"]
    return result


def replace_step(source: str, name: str, target: str, replacement: str) -> str:
    doc = parse(source)
    i, j = locate(doc, name, target)
    steps = doc[i].steps
    line = steps[j].line
    if not replacement.strip() or replacement.splitlines() != [replacement] or "--" in replacement:
        raise ParseError(line, replacement, "one proof step without comments or line breaks")

    lines = source.split("\n")
    original = lines[line - 1]
    code = original.partition("--")[0]
    indent = original[: len(code) - len(code.lstrip())]
    suffix = original[len(code.rstrip()) :]
    replacement = replacement.strip()

    shortcuts = ("clearly ", "obviously ", "therefore ")
    is_shortcut = steps[j].text.startswith("by ") or (
        steps[j].text.startswith(shortcuts) and " by " not in steps[j].text
    )
    # Reparse prose in context so witness substitution and a surrounding
    # since/therefore pair impose exactly the same constraints as on first read.
    prose = steps[j].premise is not None or (
        is_shortcut and replacement.startswith((*shortcuts, "by "))
    )
    if not prose:
        split = doc[i].split
        first = j == 0 or (split is not None and j == split.boundary)
        parse_step(replacement, None if first else steps[j - 1].goal.right, line)
        if is_shortcut:
            newline = "\r\n" if original.endswith("\r") else "\n"
            replacement = f"calculation{newline}{indent}  {replacement}"

    lines[line - 1] = indent + replacement + suffix
    changed = "\n".join(lines)
    parse(changed)
    return changed


def _write_if_current(path: Path, old: str, new: str):
    # Coordinate concurrent Lath writers across inode replacement. Re-read
    # under the lock after the potentially long Lean verification.
    try:
        import fcntl
    except ImportError as error:
        raise Conflict("Atomic edits require POSIX directory locking.") from error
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
    budget: int = DEFAULT_BUDGET,
    backend: LeanWorker | None = None,
) -> dict:
    source = path.read_bytes().decode()
    if (apply or expected is not None) and expected != revision(source):
        raise Conflict("stale revision, inspect the step again")
    changed = replace_step(source, name, target, replacement)
    options = {"backend": backend} if backend is not None else {}
    before = verify(source, budget=budget, **options)
    after = verify(changed, against=source, budget=budget, **options)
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
            step_audit = audit_step(changed, after, i, j, backend=backend)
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
