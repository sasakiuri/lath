"""Generate the complete zeta23 source tree and compare it to the entry build."""

import json

from tests.formal_audit import encode
from tests.formal_emission import EVIDENCE, SOURCES, compile_module
from tests.formal_reference import file_hash
from tests.formal_zeta_library import check_tactic
from tools.formal_projects import digest, module_file, require
from tools.formal_zeta import COMPLETE, fingerprint
from tools.recover_zeta import RECORDS, TACTIC, TACTIC_IMPORTS, notice, relative


LIBRARY = "96c17970e947ac7a388945d4f4e6b6dab0ea59f6c71ccf7678929820709b1758"
MANUSCRIPTS = SOURCES / "zeta23"


def reference(project, imports):
    path = EVIDENCE / "RP10-library.json"
    require(file_hash(path) == LIBRARY and LIBRARY in (EVIDENCE / "RP10-library.md").read_text(),
            "Unbound zeta23 library")
    baseline = json.loads(path.read_bytes())
    require(fingerprint(baseline["records"]) == RECORDS, "Changed physical inventory")
    check_tactic(baseline["tactic"], dict(baseline["tactic"], declarations=[]), {})
    headers = {m: row["imports"] for m, row in baseline["modules"].items()}
    headers[TACTIC] = TACTIC_IMPORTS
    require(fingerprint(headers) == COMPLETE
            and headers == {m: imports[m] for m in project.modules}, "Different import graph")
    return baseline


def source_files(project, directory=MANUSCRIPTS):
    expected = {m: directory / relative(m) for m in project.library}
    paths = set((directory / "Zeta23").rglob("*.lath"))
    require(len(expected) == 188 and paths == set(expected.values())
            and all(p.is_file() and p.resolve() == p for p in paths),
            "Missing, linked or unexpected library manuscript")
    return expected


def emit(module, source, original, imports, baseline):
    require(source.startswith(notice(module, original)), f"Missing original notices in {module}")
    rows = {} if module == TACTIC else baseline["records"][module]
    expected = dict(modules={module: dict(count=len(rows), imports=imports)},
                    declarations={n: dict(module=module) for n in rows})
    code, receipt = compile_module(None, module, source, expected, (None, None, None))
    require(code != original, f"Original implementation {module}")
    return code, dict(receipt, original=digest(original), path="zeta23/" + relative(module).as_posix())


def render(project, files, solution, imports, baseline):
    """The compiler gets manuscript text only. Each module has its own physical roster."""
    generated = {project.solution: solution}
    names = source_files(project)
    for i, (m, path) in enumerate(names.items(), 1):
        name = module_file(m)
        source = path.read_bytes().decode()
        files[name], generated[m] = emit(m, source, files[name], imports[m], baseline)
        if i % 20 == 0 or i == len(names):
            print("  emitted", i, "of", len(names), "library modules", flush=True)
    count = sum(len(generated[m]["targets"]) for m in names)
    require(count == 6114, "Missing physical declarations")
    print("  generated", count, "physical library declarations and",
          len(solution["targets"]), "entry declarations", flush=True)
    return files, generated


def module_report(tactic):
    return dict(imports=tactic["imports"], declarations=len(tactic["declarations"]),
                inventorySHA256=digest(encode(tactic)), reachable=[])


def compare_entry(entry, candidate, library):
    """Account for precisely the omitted elaboration commands, including their origins."""
    for key in ("challenge", "observed", "definitions", "definitionsSHA256", "proofs",
                "upstreamProofs", "comparator"):
        require(encode(entry[key]) == encode(candidate[key]), f"Changed entry observation {key}")
    original = library["tactic"]
    count = len(original["declarations"])
    before = entry["audit"]
    require(before["graphSHA256"] == library["targetSHA256"]
            and before["modules"][TACTIC] == module_report(original), "Different entry inventory")
    expected = dict(before, modules=dict(before["modules"]),
                    localDeclarations=before["localDeclarations"] - count)
    expected["modules"][TACTIC] = module_report(dict(original, declarations=[]))
    require(encode(candidate["audit"]) == encode(expected), "Different target or module audit")
    owned = entry["origins"]
    remaining = dict(owned, owned=owned["owned"] - count, occurrences=owned["occurrences"] - count)
    require(remaining == candidate["origins"] == library["origins"], "Different proof origins")
