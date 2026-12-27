"""Independent full-library observations for the public development projects.

Run the reference capture against the original, qualified object tree only.
The candidate must make its own objects and undergo the same inspection.
No compiler, conversion or proposed proof is used to form the reference.
"""

import argparse
from collections import defaultdict
from dataclasses import replace
import gzip
import json
import os
from pathlib import Path
import subprocess

from tests.formal_audit import KINDS, checksum, encode, names, read_records
from tests.formal_proofs import check_baseline, lean_env
from tests.formal_reference import ROOT, INSPECT, command, file_hash, objects
from tools.formal_declarations import inventories
from tools.formal_projects import ANTHROPIC, AXIOMS, OPENAI, digest, environment, git, require


DECLARATIONS = INSPECT.with_name("Declarations.lean")
CLOSURE = INSPECT.with_name("Closure.lean.in")
KINDS_BY_TAG = {"definition": "def", "theorem": "theorem", "inductive": "inductive",
                "constructor": "ctor", "recursor": "rec"}
DATA = ("LathDeclarations.jsonl", "LathEdges.jsonl")


def audit_source(project, retained):
    """Only checked-in observers and pinned module names enter this Lean script."""
    require(set(retained) <= set(project.modules), "Foreign retained module")
    modules = "#[" + ", ".join("`" + n for n in project.modules) + "]"
    upstream = "#[" + ", ".join("`" + n for n in retained) + "]"
    driver = f"import {project.solution}\n" + INSPECT.read_text()
    driver += "\n" + DECLARATIONS.read_text().removeprefix("import Lean\n")
    driver += "\n" + CLOSURE.read_text()
    return (driver + "\nset_option maxHeartbeats 800000000 in\nrun_meta do\n"
            + f"  Lath.Reference.inspectAll {modules} `{project.challenge} {upstream}\n"
            + f"  Lath.Declarations.inspect {modules}\n")


def edges(stream):
    collected = {}

    def dependencies():
        for line in stream:
            if not line.startswith("Lath.axioms "):
                yield line
                continue
            report = json.loads(line.split(" ", 1)[1])
            require(isinstance(report, dict) and set(report) == {"name", "module", "axioms"}
                    and names([report["name"], report["module"]], unique=False)
                    and names(report["axioms"]) and set(report["axioms"]) <= set(AXIOMS)
                    and report["name"] not in collected, "Invalid or duplicate axiom record")
            collected[report["name"]] = report
    modules, claims, graph = read_records(dependencies())
    require(graph and collected and not modules and not claims, "Missing or foreign edge records")
    return graph, collected


def reached_by(graph, starts):
    pending = list(starts)
    used = set()
    while pending:
        n = pending.pop()
        if n in used:
            continue
        require(n in graph, f"Missing dependency {n}")
        used.add(n)
        pending.extend(graph[n]["dependencies"])
    return used


def axiom_closures(graph, local, challenge):
    """Reverse each axiom's edges once. Cycles in inductive families are fine."""
    parents = defaultdict(set)
    observed = {name: set() for name in local}
    axioms = []
    for name, info in graph.items():
        require(info["kind"] in KINDS and info["module"] != challenge,
                f"Invalid dependency {name}")
        for dep in info["dependencies"]:
            parents[dep].add(name)
        if info["kind"] == "axiom":
            require(name in AXIOMS, f"Unapproved axiom {name}")
            axioms.append(name)
    require(reached_by(graph, local) == graph.keys(), "Unattached dependency")
    for axiom in axioms:
        pending, seen = [axiom], set()
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            if current in observed:
                observed[current].add(axiom)
            pending.extend(parents[current])
    return {name: sorted(used) for name, used in observed.items()}


def companion(group, row, graph, records):
    """Check the exact body after redirecting recursive evaluation to a total function."""
    name = row["display"]
    path = row["name"]
    parent = name.removesuffix("._unsafe_rec")
    total = records.get(parent)
    require(path[-1] == "_unsafe_rec" and parent != name and total
            and total["name"] == path[:-1] and not total["partial"] and not total["unsafe"]
            and total["type"] == records[name]["type"] and total["parameters"] == row["parameters"]
            and total["kind"] == records[name]["kind"] == "definition",
            f"Nonlogical companion has no matching total parent {name}")
    require(name in graph[name]["dependencies"] and all(
        name not in data["dependencies"] for key, data in graph.items() if key != name),
        f"Evaluation code used as evidence {name}")
    revised = []
    for term in group.terms:
        if term[0] == "constant" and term[1] == path:
            term = ["constant", total["name"], term[2]]
        revised.append(term)
    changed = replace(group, terms=revised).inspect()[name]
    require(changed["values"] != records[name]["values"], "Missing evaluator self reference")
    return {"values": changed["values"],
            "dependencies": sorted((set(graph[name]["dependencies"]) - {name}) | {parent})}


def audit_modules(project, stream, graph, collected, baseline, *, retained):
    """Require one complete typed record and two independent axiom readings per local name."""
    local = {n for n, r in graph.items() if r["module"] in project.modules}
    require(local == collected.keys(), "Incomplete local axiom report")
    observed = axiom_closures(graph, local, project.challenge)
    entries, modules, companions = {}, {}, {}
    target_graph = reached_by(graph, project.targets)
    for group in inventories(stream, project.modules):
        records = group.inspect()
        module = group.module
        inventory = dict(name=module, imports=group.imports, declarations=sorted(records))
        expected = baseline["audit"]["modules"][module]
        require(digest(encode(inventory)) == expected["inventorySHA256"],
                f"Changed declaration inventory in {module}")
        modules[module] = {"imports": group.imports, "count": len(records),
                           "expressions": len(group.terms), "inventorySHA256": digest(encode(inventory))}
        for row in group.declarations:
            name = row["display"]
            info = records[name]
            require(name in local and name not in entries and not info["unsafe"]
                    and graph[name]["module"] == collected[name]["module"] == module
                    and graph[name]["kind"] == KINDS_BY_TAG[info["kind"]], f"Wrong owner or kind {name}")
            if info["partial"]:
                require(module in retained and name not in target_graph, f"Partial dependency {name}")
                companions[name] = companion(group, row, graph, records)
            require(observed[name] == collected[name]["axioms"], f"Wrong axiom closure {name}")
            direct = sorted(".".join(map(str, path)) for path in group.dependencies(row))
            require(direct == graph[name]["dependencies"], f"Disagreeing operands for {name}")
            entries[name] = dict(module=module, **info, axioms=observed[name],
                                 local=sorted(local.intersection(direct)),
                                 external=sorted(set(direct)-local))
    require(entries.keys() == local, "Missing local declaration")
    encoded = {name: encode(row) for name, row in graph.items()}
    targets = checksum(encoded, target_graph)
    if tuple(retained) == project.modules:
        require(targets == baseline["audit"]["graphSHA256"], "Changed original reachable graph")
    return {
        "modules": modules, "declarations": entries, "evaluationCompanions": companions,
        "graph": {"total": len(graph), "local": len(local), "targets": len(target_graph),
                  "targetSHA256": targets, "sha256": checksum(encoded, graph.keys())},
    }


def read_observations(project, path, baseline, *, retained):
    with (path / DATA[1]).open(encoding="utf-8") as rows:
        graph, collected = edges(rows)
    with (path / DATA[0]).open(encoding="utf-8") as stream:
        report = audit_modules(project, stream, graph, collected, baseline, retained=retained)
    report["observations"] = {k: file_hash(path / k) for k in DATA}
    return report, graph


def exterior(graph, local, changes):
    """Compare all paths from *every* local root up to separately checked changes."""
    require(changes and set(changes) <= set(local), "Missing separate proof")
    fixed = graph.copy()
    for name in changes:
        fixed[name] = dict(graph[name], dependencies=[])
    outside = reached_by(fixed, local)
    return {"roots": sorted(changes), "reachable": len(outside),
            "sha256": checksum({n: encode(fixed[n]) for n in outside}, outside)}


def compare_inventory(reference, candidate, retained, alternative_proofs):
    """Every permitted non-identical proof also has a separate checked witness."""
    before, after = reference["declarations"], candidate["declarations"]
    require(before.keys() == after.keys() and reference["modules"].keys() == candidate["modules"].keys(),
            "Missing or extra local declarations")
    require(set(alternative_proofs) <= before.keys(), "Missing alternative proof")
    comparisons = {}
    for name, record in before.items():
        actual = after[name]
        want = dict(record)
        mode = "identical"
        if name in reference["evaluationCompanions"] and record["module"] not in retained:
            companion_data = reference["evaluationCompanions"][name]
            deps = set(companion_data["dependencies"])
            want.update(values=companion_data["values"], partial=False,
                        local=sorted(deps & before.keys()), external=sorted(deps-before.keys()))
            mode = "totalEquation"
        if name in alternative_proofs:
            require(record["kind"] == "theorem" and record["module"] not in retained,
                    f"Invalid alternative {name}")
            # The named witness has to bind the exact value and operands
            # in the observed candidate, even on a successful type check.
            witness = alternative_proofs[name]
            require(set(witness) == {"values", "local", "external"},
                    f"Incomplete proof witness {name}")
            want.update(witness)
            mode = "separateProof"
        require(want == actual, f"Changed declaration {name}: " +
                ", ".join(k for k in want if want[k] != actual.get(k)))
        comparisons[name] = mode
    require(reference["exterior"] == candidate["exterior"], "Changed external dependency")
    require(set(candidate["evaluationCompanions"]) == {
        n for n in reference["evaluationCompanions"] if before[n]["module"] in retained
    }, "Unexpected partial helper")
    return comparisons


def inspect_library(project, path, env, baseline, retained, log, output):
    """Run only inside a freshly generated candidate root."""
    script = path / "LathLibrary.lean"
    require(not script.exists() and all(not (path / name).exists() for name in DATA),
            "Stale library observation")
    script.write_text(audit_source(project, retained), encoding="utf-8")
    command(path, env, ["lake", "env", "lean", script.name], log, output)
    report, graph = read_observations(project, path, baseline, retained=retained)
    log[-1].update(sourceSHA256=file_hash(script), observations=report["observations"])
    if output:
        for name in DATA:
            with (path / name).open("rb") as raw, gzip.open(output / (name + ".gz"), "xb") as saved:
                saved.writelines(raw)
    return report, graph


def changes(project):
    # Only the listed roots use separately authored evidence.
    if project == OPENAI:
        return ("OAI.ExactModuli.half_envelope", "OAI.ExactModuli.no_equivalent_auc")
    return ("IspMinimal.le_of_sq_le", "IspMinimal.ℓ2_separable",
            "IspMinimal.ℓ2_not_finiteDimensional")


def trusted_source(project):
    reference = ROOT / "docs/evidence" / (project.task + "-reference.json")
    baseline = json.loads(reference.read_text())
    check_baseline(project, baseline)
    require("report SHA256 " + file_hash(reference) in
            reference.with_name(project.task + ".txt").read_text(), "Unbound reference report")
    return reference, baseline


def freeze(project, directory):
    """Use the pinned build only for the original inspection, never for a candidate."""
    base, baseline = trusted_source(project)
    root = Path(os.environ["LATH_FORMAL_MATH_ROOT"]).resolve(strict=True)
    path = root / project.checkout / project.directory
    env = environment(root, project)
    sources = project.inputs(root)
    require({n: digest(data) for n, data in sources.items()} == baseline["inputs"], "Foreign sources")
    require(project.packages(root, sources, env)[1] == baseline["packages"], "Foreign packages")
    require(objects(path, project.import_roots) == baseline["objects"], "Foreign reference objects")
    lean = lean_env(path, env)
    directory.mkdir()
    script = directory / "OriginalLibrary.lean"
    script.write_text(audit_source(project, project.modules), encoding="utf-8")
    with (directory / "OriginalLibrary.txt").open("xb") as out:
        subprocess.run(["lean", "-DwarningAsError=true", script.name], cwd=directory, env=lean,
                       stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT,
                       timeout=1800, check=True)
    report, graph = read_observations(project, directory, baseline, retained=project.modules)
    report["exterior"] = exterior(graph, report["declarations"],
                                  [*changes(project), *report["evaluationCompanions"]])
    require(objects(path, project.import_roots) == baseline["objects"], "Changed reference objects")
    require(project.inputs(root) == sources and project.packages(root, sources, env)[1]
            == baseline["packages"], "Changed project inputs")
    report.update(version=1, upstream=project.revision, referenceSHA256=file_hash(base),
                  lath=git(ROOT, "rev-parse", "HEAD").decode().strip(),
                  sourceSHA256=file_hash(script))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=["OA02", "RP02"])
    parser.add_argument("directory", type=Path, help="New empty output directory")
    args = parser.parse_args()
    result = freeze(OPENAI if args.project == "OA02" else ANTHROPIC, args.directory)
    print(json.dumps(result, ensure_ascii=False, sort_keys=True, separators=(",", ":")))
