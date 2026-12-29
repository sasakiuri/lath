"""Cross-check all physical zeta23 terms against the active proof dependencies."""

import gzip
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from tests import qualification_zeta_entry
from tests.formal_audit import checksum, encode, read_records
from tests.formal_inventory import KINDS_BY_TAG, axiom_closures, edges, reached_by
from tests.formal_origins import checked_occurrences, effective_modules, physical_driver
from tests.formal_proofs import lean_env
from tests.formal_reference import INSPECT, command, file_hash, name_array
from tools.formal_declarations import inventories
from tools.formal_projects import digest, require
from tools.formal_zeta import COMPLETE, TARGETS, fingerprint
from tools.recover_zeta import RECORDS, TACTIC, TACTIC_IMPORTS


# Keep the FM3 observer and its archived source digest unchanged.
CLOSURE = INSPECT.with_name("ClosureCopies.lean.in")

# Physical inventory of the elaboration tools, complete graph and
# per-declaration results of Lean's axiom collector in the entry build.
OMITTED = "761f4332d6e2704aa91d53d5c28baac9b8070bd160845406f3c0c1d3a098cddb"
GRAPH = "7dc05cf7a59edb7467bf97af7db4d976b0c11acd98b5b829de94ff4500931271"
AXIOM_REPORTS = "2d7cd516f83a8baab4339443612a8039ac02c20ea77c8f511c028761d513f580"


def observation_modules(project):
    modules = tuple(m for m in project.modules if m != TACTIC)
    require(len(modules) == 189 and TACTIC in project.library, "Missing zeta23 module")
    return modules


def edge_driver(solution, modules):
    origins = INSPECT.with_name("Origins.lean").read_text().removeprefix("import Lean\n")
    return (f"import {solution}\n" + INSPECT.read_text() + "\n" + origins + "\n" + CLOSURE.read_text()
            + "\nset_option maxHeartbeats 8000000000 in\nrun_meta do\n"
            + f"  let modules := {name_array(modules)}\n"
            + "  let copies ← Lath.Origins.verifiedCopies modules\n"
            + "  Lath.Reference.inspectAll modules `Challenge #[] copies\n")


def check_tactic(original, candidate, graph):
    require(digest(encode(original)) == OMITTED and original["name"] == TACTIC
            and original["imports"] == TACTIC_IMPORTS and len(original["declarations"]) == 14,
            "Changed original elaboration tools")
    require(candidate == dict(original, declarations=[]), "Retained elaboration command")
    omitted = set(original["declarations"])
    require(omitted.isdisjoint(graph)
            and all(row["module"] != TACTIC and omitted.isdisjoint(row["dependencies"])
                    for row in graph.values()),
            "Dependency on omitted elaboration tool")


def compare_edges(group, records, graph):
    for row in group.declarations:
        name = row["display"]
        info = records[name]
        require(not info["unsafe"] and not info["partial"] and name in graph
                and KINDS_BY_TAG[info["kind"]] == graph[name]["kind"],
                f"Unreviewed declaration {name}")
        direct = sorted(".".join(map(str, path)) for path in group.dependencies(row))
        require(direct == graph[name]["dependencies"], f"Different operands for {name}")


def closures(active, unique, graph, collected, reachable, targets):
    require(unique == collected.keys(), "Incomplete axiom collection")
    observed = axiom_closures(graph, unique, "Challenge")
    for module, part in active.items():
        for name in part["declarations"]:
            require(graph[name]["module"] == module, f"Wrong active owner of {name}")
    for name, row in collected.items():
        require(row["module"] == graph[name]["module"] and observed[name] == row["axioms"],
                f"Wrong axiom closure for {name}")
    require(reachable.keys() == reached_by(graph, targets)
            and all(row == graph[name] for name, row in reachable.items()),
            "Target dependencies disagree with full graph")
    return observed


def check_library(modules, declarations, origins, dependencies, audit, original_tactic=None):
    """Compare the physical export, import trace and two separate dependency walks."""
    graph, collected = edges(dependencies)
    physical, targets, reachable = read_records(audit)
    require(TACTIC in physical, "Missing elaboration module")
    tactic = physical.pop(TACTIC)
    if original_tactic is None:
        original_tactic, tactic = tactic, dict(tactic, declarations=[])
    check_tactic(original_tactic, tactic, graph)
    require(set(modules) == physical.keys() and set(TARGETS) == targets.keys(),
            "Missing physical module or target")
    active, copies = effective_modules(physical, origins, TARGETS, graph)
    entries, sources = {}, {}
    for group in inventories(declarations, modules):
        name = group.module
        rows = entries[name] = group.inspect()
        require(group.imports == physical[name]["imports"]
                and sorted(rows) == physical[name]["declarations"],
                f"Different physical inventory for {name}")
        compare_edges(group, rows, graph)
        sources[name] = {"count": len(rows), "imports": group.imports,
                         "recordsSHA256": digest(encode(rows))}
    imports = {m: info["imports"] for m, info in sources.items()}
    require(fingerprint({**imports, TACTIC: TACTIC_IMPORTS}) == COMPLETE,
            "Different zeta23 import graph")
    require(fingerprint(entries) == RECORDS, "Changed physical term or metadata")
    checked_occurrences(entries, copies)
    unique = {n for rows in entries.values() for n in rows}
    observed = closures(active, unique, graph, collected, reachable, TARGETS)
    encoded = {name: encode(row) for name, row in graph.items()}
    require(checksum(encoded, graph.keys()) == GRAPH and digest(encode(collected)) == AXIOM_REPORTS,
            "Changed dependency or axiom graph")
    print("  physical", copies["occurrences"], "owned", copies["owned"],
          "repeated groups", copies["groups"], "copy identities", len(copies["copies"]), flush=True)
    print("  checked axioms", len(observed), "dependencies", len(graph),
          "reachable from targets", len(reachable), flush=True)
    return dict(records=entries, modules=sources, origins=copies, tactic=original_tactic,
                recordsSHA256=RECORDS, graphSHA256=GRAPH, axiomsSHA256=AXIOM_REPORTS,
                axioms=observed, dependencies=len(graph), reachable=len(reachable),
                targetSHA256=checksum(encoded, reachable))


def observe(project, path, env, log, output, *, original_tactic=None):
    """Inspect in fresh directories so entry, physical and dependency exports cannot mix."""
    if output:
        output = output / "physical"
        output.mkdir()
    modules = observation_modules(project)
    lean = lean_env(path, env)
    drivers = (
        ("Physical", physical_driver(project.solution, modules), "LathDeclarations.jsonl"),
        ("Edges", edge_driver(project.solution, modules), "LathEdges.jsonl"),
    )
    with TemporaryDirectory(prefix="zeta-observers-") as temporary:
        root = Path(temporary)
        files = {}
        for label, source, data in drivers:
            folder = root / label
            folder.mkdir()
            script = folder / (label + ".lean")
            script.write_text(source, encoding="utf-8")
            command(folder, lean, ["lean", "-s", "65536", script.name], log, output, timeout=10800)
            log[-1].update(sourceSHA256=file_hash(script), records={})
            for name in (data, "LathOrigins.jsonl"):
                here = folder / name
                value = log[-1]["records"][name] = file_hash(here)
                if name in files:
                    require(value == file_hash(files[name]), "Changing physical proof origins")
                    continue
                files[name] = here
                if output:
                    with here.open("rb") as src, gzip.open(output / (name + ".gz"), "xb") as dest:
                        shutil.copyfileobj(src, dest)
        with (files["LathDeclarations.jsonl"].open(encoding="utf-8") as terms,
              files["LathOrigins.jsonl"].open(encoding="utf-8") as origins,
              files["LathEdges.jsonl"].open(encoding="utf-8") as deps,
              (path / "LathAudit.jsonl").open(encoding="utf-8") as audit):
            return check_library(modules, terms, origins, deps, audit, original_tactic)


class Reference(qualification_zeta_entry.Entry):
    """Reproduce the conversion input in a clean, upstream-library entry build."""

    task = "RP10-library"

    def test_targets(self):
        self.assertIsNotNone(self.output, "Set LATH_FORMAL_RESULTS to a fresh results directory")
        super().test_targets()
        result = observe(self.project, self.path, self.env, self.log, self.output)
        data = encode(result)
        with (self.output / "RP10-library.json").open("xb") as stream:
            stream.write(data)
        self.record["librarySHA256"] = digest(data)
        print("  reference library", digest(data), flush=True)
