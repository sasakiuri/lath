"""The Lean boundary. Conversion and local analysis do not imply verification."""

import re
import subprocess
from dataclasses import replace
from itertools import zip_longest
from pathlib import Path

from .backend import BackendError, LeanWorker, checked_result
from .check import analyze, branches, materialize, naturalize, revision, statement
from .model import Document, Theorem
from .rules import DEFAULT_BUDGET
from .syntax import lean_header, parse, render

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})


def read_axioms(output: str, name: str) -> list[str] | None:
    """Fail closed if Lean's report is missing or its format has changed."""
    empty = f"'{name}' does not depend on any axioms"
    if empty in output.splitlines():
        return []
    match = re.search(
        rf"^'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]$",
        output,
        re.MULTILINE,
    )
    if match:
        return sorted(entry.strip() for entry in match[1].split(","))
    return None


def _automatic(doc: Document) -> list[str]:
    return [t.claim.name for t in doc if any(s.reason == "auto" for s in t.steps)]


def _audit_plan(doc: Document, expand: str | None):
    """Use one independent encoding of the expected declarations on both backends."""
    names = [d.name for d in doc.definitions] + [t.claim.name for t in doc]
    requested = _automatic(doc)
    if expand is not None:
        if expand not in names:
            raise ValueError(f"No declaration named {expand}")
        if expand not in requested:
            requested.append(expand)
    checks = [
        f"example ({d.parameter} : ℝ) : _root_.{d.name} {d.parameter} = {d.body} := rfl"
        for d in doc.definitions
    ] + [f"example : {statement(t.claim)} := @{t.claim.name}" for t in doc]
    return names, requested, checks


def _run_worker(code, doc, expand, backend, search, budget):
    names, requested, checks = _audit_plan(doc, expand)
    requested.extend(d.name for d in doc.definitions if d.name not in requested)
    if any(name not in names for name in search):
        raise ValueError("Lean search requires a declaration in this document")
    params = {
        "code": "\n".join([code, *checks, ""]),
        "names": names,
        "expand": requested,
        "search": list(dict.fromkeys(search)),
        "budget": budget,
    }
    try:
        raw = backend.request("verify", params)
    except BackendError as error:
        return {"status": "unavailable", "code": error.code, "message": str(error)}
    result = checked_result(raw, names, requested, ALLOWED)
    if result["status"] == "accepted":
        expected = ["def"] * len(doc.definitions) + ["theorem"] * len(doc)
        if [entry.get("kind") for entry in result["declarations"]] != expected:
            return {"status": "audit_failed", "message": "Unexpected Lean declaration kind."}
        if expand is not None:
            result["expanded"] = result["expansions"][expand]
    return result


def _run_lean(code: str, doc: Document, expand: str | None = None) -> dict:
    names, requested, checks = _audit_plan(doc, expand)
    audit = "\n".join([*checks, *(f"#print axioms {name}" for name in names)])
    for name in requested:
        audit += (
            "\nset_option pp.proofs true in\nset_option pp.deepTerms true in"
            "\nset_option pp.maxSteps 100000 in"
            f"\nset_option pp.explicit true in\nset_option pp.notation false in\n#print {name}\n"
        )
    try:
        run = subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", "--stdin"],
            cwd=ROOT,
            input=f"{code}\n{audit}\n",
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
        return {
            "status": "rejected" if rejected else "unavailable",
            "message": output.strip(),
        }
    axioms = {}
    for name in names:
        used = read_axioms(run.stdout, name)
        if used is None:
            return {"status": "audit_failed", "message": output.strip()}
        axioms[name] = used
    extra = {key: sorted(set(used) - ALLOWED) for key, used in axioms.items()}
    result = {"status": "accepted", "axioms": axioms, "unapproved": extra}
    if requested:
        # All #print commands follow the axiom audit. Split on declaration headers
        # so that each entry contains exactly one elaborated proof.
        headers = list(
            re.finditer(r"^(?:theorem|def|noncomputable def) (\w+) :", run.stdout, re.MULTILINE)
        )
        if [h[1] for h in headers] != requested:
            return {"status": "audit_failed", "message": output.strip()}
        ends = [h.start() for h in headers[1:]] + [len(run.stdout)]
        result["expansions"] = {
            h[1]: run.stdout[h.start() : end].rstrip() for h, end in zip(headers, ends)
        }
        if any("⋯" in term for term in result["expansions"].values()):
            return {"status": "audit_failed", "message": "Lean abbreviated an expanded proof."}
        if expand is not None:
            result["expanded"] = result["expansions"][expand]
    return result


def claims(doc: Document) -> tuple:
    return tuple(theorem.claim for theorem in doc)


def _check_emission(
    doc: Document,
    report: dict,
    *,
    lean_source: str | None = None,
    expand: str | None = None,
    budget: int = DEFAULT_BUDGET,
    backend: LeanWorker | None = None,
    search: tuple[str, ...] = (),
) -> dict:
    """Check the exact explicit proof before asking Lean to elaborate it."""
    try:
        explicit = materialize(doc, report, budget=budget)
        code = render(explicit, lean=True) if lean_source is None else lean_source
        report["generatedLean"] = code
        if parse(code, lean=True) != explicit:
            return {"status": "conversion_mismatch"}
    except ValueError as error:
        return {"status": "conversion_mismatch", "message": str(error)}
    if backend is not None:
        return _run_worker(code, doc, expand, backend, search, budget)
    if search:
        raise ValueError("Lean search requires the structured backend")
    return _run_lean(code, doc) if expand is None else _run_lean(code, doc, expand)


def verify(
    source: str,
    *,
    against: str | None = None,
    lean: bool = False,
    baseline_lean: bool | None = None,
    expand: str | None = None,
    budget: int = DEFAULT_BUDGET,
    backend: LeanWorker | None = None,
    search: tuple[str, ...] = (),
) -> dict:
    baseline = source if against is None else against
    baseline_format = lean if baseline_lean is None or against is None else baseline_lean
    original = parse(baseline, lean=baseline_format)
    doc = original if against is None else parse(source, lean=lean)
    report = analyze(doc, source, budget=budget)
    report["baselineRevision"] = revision(baseline)
    report["definitionsPreserved"] = doc.definitions == original.definitions
    report["statementPreserved"] = (
        claims(doc) == claims(original) and report["definitionsPreserved"]
    )

    result = {"status": "not_run"}
    if not report["diagnostics"] and not report["obligations"]:
        result = _check_emission(
            doc,
            report,
            lean_source=source if lean else None,
            expand=expand,
            budget=budget,
            backend=backend,
            search=search,
        )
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


def audit_step(
    source: str, report: dict, i: int, j: int, *, backend: LeanWorker | None = None
) -> dict:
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
    complete = [k for k in range(i) if report["declarations"][k]["localChecksPassed"]]
    previous = [doc[k] for k in complete]
    subset = Document((*previous, isolated), doc.definitions)
    # Reuse the original search results. An unrelated hole must neither block
    # materializing the selected step nor become an assumption in its proof.
    declarations = [report["declarations"][k] for k in complete]
    result = _check_emission(
        subset, {"declarations": [*declarations, {"steps": [context]}]}, backend=backend
    )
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


def _core_signature(report):
    """Exact elaborated types and definition bodies. Preserve proof syntax separately."""
    entries = report["lean"].get("declarations")
    if entries is None or report["lean"]["status"] != "accepted":
        return None
    return [
        (
            d["name"],
            d["kind"],
            d["levelParams"],
            d["typeExpr"],
            d["bodyExpr"] if d["kind"] == "def" else None,
        )
        for d in entries
    ]


def roundtrip(
    source: str,
    *,
    lean: bool = False,
    budget: int = DEFAULT_BUDGET,
    backend: LeanWorker | None = None,
) -> dict:
    original = parse(source, lean=lean)
    before = verify(source, lean=lean, budget=budget, backend=backend)
    try:
        first = materialize(original, before, budget=budget)
        if lean:
            middle = parse(render(naturalize(original, budget=budget)))
            second = materialize(middle, budget=budget)
            returned = render(second, lean=True)
        else:
            middle = second = parse(render(first, lean=True), lean=True)
            back = naturalize(middle, budget=budget) if _automatic(original) else middle
            returned = render(back)
        final = parse(returned, lean=lean)
        after = verify(returned, against=source, lean=lean, budget=budget, backend=backend)
        last = materialize(final, after, budget=budget)
    except ValueError as error:
        # No round trip exists if even one automatic step cannot be reconstructed.
        return {
            "statementPreserved": None,
            "definitionsPreserved": None,
            "proofPreserved": False,
            "textPreserved": None,
            "commentsPreserved": None,
            "axiomsPreserved": None,
            "corePreserved": None,
            "before": before,
            "after": None,
            "message": str(error),
            "verified": False,
        }
    definitions = original.definitions == middle.definitions == final.definitions
    same = definitions and claims(original) == claims(middle) == claims(final)
    proof = first == second == last
    comments = [tuple(text for _, text in doc.comments) for doc in (original, middle, final)]
    same_comments = comments[0] == comments[1] == comments[2]
    left, right = before["lean"].get("axioms"), after["lean"].get("axioms")
    same_axioms = left == right if left is not None and right is not None else None
    first_core, last_core = _core_signature(before), _core_signature(after)
    same_core = (
        first_core == last_core if first_core is not None and last_core is not None else None
    )
    return {
        "corePreserved": same_core,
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
            and (backend is None or same_core)
            and before["verified"]
            and after["verified"]
        ),
    }
