"""The Lean boundary. Conversion and local analysis do not imply verification."""

import re
import subprocess
from dataclasses import replace
from itertools import zip_longest
from pathlib import Path

from .check import analyze, branches, revision, statement
from .model import Document, Theorem
from .syntax import lean_header, parse, render

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})


def read_axioms(output: str, name: str) -> list[str] | None:
    """Fail closed if Lean's report is missing or its format has changed."""
    empty = f"'{name}' does not depend on any axioms"
    if empty in output.splitlines():
        return []
    match = re.search(
        rf"^'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]$", output, re.MULTILINE
    )
    if match:
        return sorted(entry.strip() for entry in match[1].split(","))
    return None


def _run_lean(code: str, doc: Document, expand: str | None = None) -> dict:
    # Check each declaration against a second encoding of its fixed type. The
    # theorem header uses named parameters; this check uses explicit ∀ and →.
    definitions = "\n".join(
        f"example ({d.parameter} : ℝ) : _root_.{d.name} {d.parameter} = {d.body} := rfl\n#print axioms {d.name}"
        for d in doc.definitions
    )
    audit = "\n".join(
        f"example : {statement(t.claim)} := @{t.claim.name}\n#print axioms {t.claim.name}"
        for t in doc
    )
    names = [d.name for d in doc.definitions] + [t.claim.name for t in doc]
    if expand is not None:
        # Only identifiers already parsed from the declaration list can reach Lean.
        if expand not in names:
            raise ValueError(f"No declaration named {expand}")
        audit += (
            f"\nset_option pp.explicit true in\nset_option pp.notation false in\n#print {expand}\n"
        )
    try:
        run = subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", "--stdin"],
            cwd=ROOT,
            input=f"{code}\n{definitions}\n{audit}\n",
            text=True,
            capture_output=True,
            timeout=90,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        return {"status": "unavailable", "message": str(error)}
    output = run.stdout + run.stderr
    if run.returncode:
        # Errors loading imports or running Lake are not proof rejections.
        rejected = re.search(r"^<stdin>:(?:[2-9]|\d{2,}):\d+: error:", output, re.MULTILINE)
        return {"status": "rejected" if rejected else "unavailable", "message": output.strip()}
    axioms = {}
    for name in names:
        used = read_axioms(run.stdout, name)
        if used is None:
            return {"status": "audit_failed", "message": output.strip()}
        axioms[name] = used
    extra = {key: sorted(set(used) - ALLOWED) for key, used in axioms.items()}
    result = {"status": "accepted", "axioms": axioms, "unapproved": extra}
    if expand is not None:
        match = re.search(
            rf"^(?:theorem|def|noncomputable def) {re.escape(expand)} :", run.stdout, re.MULTILINE
        )
        if not match:
            return {"status": "audit_failed", "message": output.strip()}
        result["expanded"] = run.stdout[match.start() :].rstrip()
    return result


def claims(doc: Document) -> tuple:
    return tuple(theorem.claim for theorem in doc)


def verify(
    source: str,
    *,
    against: str | None = None,
    lean: bool = False,
    baseline_lean: bool | None = None,
    expand: str | None = None,
) -> dict:
    baseline = source if against is None else against
    baseline_format = lean if baseline_lean is None or against is None else baseline_lean
    original = parse(baseline, lean=baseline_format)
    doc = original if against is None else parse(source, lean=lean)
    report = analyze(doc, source)
    report["baselineRevision"] = revision(baseline)
    report["definitionsPreserved"] = doc.definitions == original.definitions
    report["statementPreserved"] = (
        claims(doc) == claims(original) and report["definitionsPreserved"]
    )

    result = {"status": "not_run"}
    if not report["diagnostics"]:
        code = source if lean else render(doc, lean=True)
        if parse(code, lean=True) != doc:
            result = {"status": "conversion_mismatch"}
        else:
            result = _run_lean(code, doc) if expand is None else _run_lean(code, doc, expand)
    # A changed declaration may pass Lean. Retain that result independently
    # of the mismatch with the task the author originally asked to solve.
    if not report["definitionsPreserved"]:
        for old, new in zip_longest(original.definitions, doc.definitions):
            if old != new:
                report["diagnostics"].append(
                    {
                        "code": "definition.changed",
                        "revision": report["revision"],
                        "declaration": (new or old).name,
                        "source": {"line": new.line} if new else None,
                        "expected": old.render(lean) if old else None,
                        "actual": new.render(lean) if new else None,
                        "message": "A definition differs from the original task.",
                    }
                )
    if not report["statementPreserved"]:
        for old, new in zip_longest(original, doc):
            if old and new and old.claim == new.claim:
                continue
            report["diagnostics"].append(
                {
                    "code": "claim.changed",
                    "revision": report["revision"],
                    "declaration": (new or old).claim.name,
                    "source": {"line": new.line} if new else None,
                    "expected": lean_header(old.claim).removesuffix(" := by") if old else None,
                    "actual": lean_header(new.claim).removesuffix(" := by") if new else None,
                    "message": "The declaration differs from the original task.",
                }
            )
    report["lean"] = result
    report["verified"] = (
        report["statementPreserved"]
        and result["status"] == "accepted"
        and not any(result["unapproved"].values())
    )
    return report


def audit_step(source: str, report: dict, i: int, j: int) -> dict:
    """Check just the selected goal in its context. Never certify the whole draft."""
    doc = parse(source)
    theorem = doc[i]
    context = report["declarations"][i]["steps"][j]
    scope = next(t.claim for _, start, t in branches(theorem) if start <= j < start + len(t.steps))
    step = theorem.steps[j]
    claim = replace(scope, variables=tuple(context["variables"]), quantifiers=(), goal=step.goal)
    isolated = Theorem(claim, (), (step,), step.line)
    # Include only complete predecessors. In particular, never abbreviate an
    # unfinished lemma as an axiom in the Lean context.
    previous = tuple(
        t for k, t in enumerate(doc[:i]) if report["declarations"][k]["localChecksPassed"]
    )
    subset = Document((*previous, isolated), doc.definitions)
    result = _run_lean(render(subset, lean=True), subset)
    return {
        "step": context["step"],
        "statement": statement(claim),
        "lean": result,
        "verified": result["status"] == "accepted" and not any(result["unapproved"].values()),
    }


def axiom_delta(before: dict, after: dict) -> dict | None:
    old, new = before["lean"].get("axioms"), after["lean"].get("axioms")
    if old is None or new is None:
        return None
    result = {}
    for name in sorted(old.keys() | new.keys()):
        left, right = set(old.get(name, [])), set(new.get(name, []))
        result[name] = {"added": sorted(right - left), "removed": sorted(left - right)}
    return result


def roundtrip(source: str, *, lean: bool = False) -> dict:
    original = parse(source, lean=lean)
    middle = parse(render(original, lean=not lean), lean=not lean)
    returned = render(middle, lean=lean)
    final = parse(returned, lean=lean)
    before = verify(source, lean=lean)
    after = verify(returned, against=source, lean=lean)
    definitions = original.definitions == middle.definitions == final.definitions
    same = definitions and claims(original) == claims(middle) == claims(final)
    proof = original == middle == final
    comments = [tuple(text for _, text in doc.comments) for doc in (original, middle, final)]
    same_comments = comments[0] == comments[1] == comments[2]
    left, right = before["lean"].get("axioms"), after["lean"].get("axioms")
    same_axioms = left == right if left is not None and right is not None else None
    return {
        "statementPreserved": same,
        "definitionsPreserved": definitions,
        "proofPreserved": proof,
        "textPreserved": source == returned,
        "commentsPreserved": same_comments,
        "axiomsPreserved": same_axioms,
        "before": before,
        "after": after,
        "verified": bool(
            same
            and proof
            and same_comments
            and same_axioms
            and before["verified"]
            and after["verified"]
        ),
    }
