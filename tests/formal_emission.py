"""Validate explicit-argument manuscript emissions before any candidate Lean invocation."""

import json
import subprocess

from tests.formal_audit import encode
from tests.formal_candidate import PREVIEW, ROOT, emit_scalar, file_hash
from tests.formal_inventory import audit_source
from tools.formal_projects import ANTHROPIC, digest, require
from tools.specification import parse


EVIDENCE = ROOT / "docs/evidence"
SOURCES = ROOT / "docs/milestones"
BACKEND = ROOT / "backends/lean/formal/Arguments.lean.in"


def reference_library(project):
    path = EVIDENCE / (project.task + "-library.json")
    record = json.loads(path.read_text())
    index = (EVIDENCE / "formal-inventories.md").read_text()
    archive = file_hash(path)
    require(archive in index and record["version"] == 1 and record["upstream"] == project.revision
            and record["referenceSHA256"] == file_hash(EVIDENCE / (project.task + "-reference.json")),
            "Foreign typed inventory")
    # Bind the historical and current scripts to a second inspection of
    # exactly the same upstream objects, including both raw streams.
    observers = EVIDENCE / "FM3-observers.json"
    require(file_hash(observers) in index, "Foreign observer record")
    repeat = json.loads(observers.read_text())[project.task]
    require(repeat["task"] == project.task and repeat["archived"] == record["lath"]
            and repeat["revision"] in index and repeat["archive"] == archive
            and repeat["observations"] == record["observations"]
            and repeat["originalObserver"] == record["sourceSHA256"]
            and repeat["observer"] == digest(audit_source(project, project.modules).encode()),
            "Unmatched inventory observer")
    return record, archive


def qualification(project, task):
    """Bind the earlier independent Core observation to that run's transcript."""
    path = EVIDENCE / (task + "-candidate.json")
    record = json.loads(path.read_text())
    require("report SHA256 " + file_hash(path) in (EVIDENCE / (task + ".txt")).read_text()
            and record["task"] == task and record["upstream"] == project.revision
            and record["reference"] == file_hash(EVIDENCE / (project.task + "-reference.json")),
            f"Unbound earlier observation {task}")
    return record


def scalar_proof(project):
    path, module, name, code = emit_scalar(project)
    task = "RP03" if project == ANTHROPIC else "OA03"
    evidence = qualification(project, task)["scalar"]
    require(file_hash(path) == evidence["manuscript"] and digest(code.encode()) == evidence["emitted"],
            "Changed scalar calculation")
    [term] = evidence["actual"]["terms"]
    require(term["name"] == name, "Foreign scalar theorem")
    return module, term, code


def source_path(project, module):
    directory = "isp-hilbert-spaces/Minimal" if project == ANTHROPIC else "Daugavet"
    return SOURCES / directory / (module.split(".")[-1] + ".lath")


def roster(data, mir):
    rows = mir["declarations"]
    families = [i for i, row in enumerate(rows) if row[0] == "family"]
    if not rows:
        require(mir["version"] == 3 and mir.get("extensions") == {"explicitImports": 1}
                and "families" not in mir and not mir["levels"] and not mir["expressions"],
                "Missing explicit imports-only marker")
        return []
    extensions = {}
    version = 1
    if families:
        version = 2
        extensions["explicitFamilies"] = 2 if any(rows[i][2] for i in families) else 1
    for term, (lo, hi) in zip(mir["expressions"], mir["termOrigins"], strict=True):
        if term[0] == "string":
            version = 4
            extensions["explicitStrings"] = 1
            require(len(term) == 2 and isinstance(term[1], str)
                    and data[lo:hi].decode() == json.dumps(term[1], ensure_ascii=False),
                    "Changed string literal")
    require(mir["version"] == version and mir.get("extensions", {}) == extensions,
            "Changed explicit term grammar")
    if not families:
        require("families" not in mir, "Unexpected family origins")
        return [row[1] for row in rows]
    require([r["declaration"] for r in mir["families"]] == families,
            "Incomplete family inventory")
    names = []
    records = iter(mir["families"])
    for i, row in enumerate(rows):
        if row[0] != "family":
            names.append(row[1])
            continue
        family = next(records)
        group = [row[1], row[1] + ".mk", row[1] + ".rec"]
        require(family["names"] == group and len(family["origins"]) == 3,
                "Wrong generated family names")
        start, end = mir["declarationOrigins"][i]
        for lo, hi in family["origins"]:
            require(start <= lo < hi <= end and data[lo:hi].decode().strip(), "Invalid family origin")
            start = hi
        names.extend(group)
    return names


def validate(source, result, module, reference, supplied):
    require(result["state"] == "pending" and result["verified"] is False
            and result["complete"] is True and result["diagnostics"] == [], "Rejected module")
    data = source.encode()
    mir, out = result["mir"], result["emission"]
    require(mir["format"] == "lath.mir.explicitArguments" and mir["grammar"] == 1
            and mir["verified"] is False and mir["unit"] == out["module"] == module
            and mir["revision"] == digest(data), "Wrong explicit source identity")
    require(len(mir["expressions"]) == len(mir["termOrigins"])
            and len(mir["declarations"]) == len(mir["declarationOrigins"]),
            "Incomplete source correspondence")
    for lo, hi in [mir["header"], *mir["termOrigins"], *mir["declarationOrigins"]]:
        require(0 <= lo < hi <= len(data) and data[lo:hi].decode().strip(), "Invalid source span")
    expected = {n for n, r in reference["declarations"].items() if r["module"] == module}
    require((expected or reference["modules"][module].get("count") == 0)
            and len(out["names"]) == len(set(out["names"]))
            and set(supplied) <= expected and set(out["names"]) == expected - set(supplied)
            and out["names"] == roster(data, mir), "Wrong declaration roster")
    require(["Init", "Init", *out["imports"]] == reference["modules"][module]["imports"],
            "Foreign explicit import")

    # Compare every emitted byte with a separately reconstructed closed
    # template. Even whitespace after the data literal is accounted for.
    header = "".join("import «" + n.replace(".", "».«") + "»\n" for n in out["imports"])
    if not expected:
        # Here a missing body could otherwise look like successful recovery.
        document = parse(source, "explicitModule")
        require(document.children[0].kind == "module", "Expected imports-only source")
        paths = [item.children[1] for item in document.children
                 if item.kind in {"module", "libraryImport"}]
        require([data[n.start:n.end].decode() for n in paths] == [module, *out["imports"]],
                "Changed imports-only source")
        require(not supplied and out["code"] == header and out["imports"],
                "Unexpected command in an imports-only module")
        return header, ""
    values = [mir[k] for k in ("levels", "expressions", "declarations")]
    literal = json.dumps(json.dumps(values, separators=(",", ":"), ensure_ascii=False),
                         ensure_ascii=False)
    backend = BACKEND.read_text()
    require(backend.count("__LATH_ARGUMENTS__") == 1, "Invalid backend template")
    body = backend.replace("__LATH_ARGUMENTS__", literal)
    require(out["code"] == header + body, "Unaccounted emission")
    return header, body


def square_parameters(proof):
    """Move the four introduced names to the declaration, retaining the checked calculation."""
    # scalar_proof pins the entire emission. In 4.34.1 unused ∀ binder
    # warnings persist the absolute build directory in the object file.
    head, sep, rest = proof.partition(" : (∀ ")
    params, comma, rest = rest.partition(", ")
    goal, intro, body = rest.partition(") := by\n  intro «a» «b» «hb» «h»\n")
    require(sep and comma and intro and body.startswith("  calc\n"), "Changed square parameters")
    return f"{head} {params} : {goal} := by\n{body}"


def compile_module(project, module, source, reference, scalar):
    scalar_module, term, proof = scalar
    supplied = [term["name"]] if module == scalar_module else []
    proc = subprocess.run([PREVIEW, "explicit-arguments"], input=source.encode(), cwd=ROOT,
                          capture_output=True, timeout=300)
    result = json.loads(proc.stdout)
    require(proc.returncode == 0 and not proc.stderr,
            f"Rejected {module}: {str(result.get('diagnostics'))[:400]}")
    header, body = validate(source, result, module, reference, supplied)
    # Drop the 4.19 import and insert the supplied proof before any
    # dependent declaration, in precisely the original module.
    supplement = proof.split("\n", 1)[1] + "\n" if supplied else ""
    if supplied and project == ANTHROPIC:
        supplement = square_parameters(supplement)
    elif supplied:
        # Mathlib as a whole prioritizes a different NeZero (2 : ℝ).
        # Select the same instances as Data.Real.Basic for this theorem
        # only. The independent Core check includes both instance operands.
        supplement = ("attribute [local instance high] IsStrictOrderedRing.toCharZero "
                      "ZeroLEOneClass.neZero.two in\n" + supplement)
    code = (header + supplement + body).encode()
    out, mir = result["emission"], result["mir"]
    return code, dict(source=digest(source.encode()), emission=digest(code),
                      mir=digest(encode(mir)), targets=out["names"], supplied=supplied,
                      imports=out["imports"], expressions=len(mir["expressions"]))
