"""Cross-check the two independent Lean project inspections."""

from hashlib import sha256
import json
import re

from lath.backend import _valid_graph
from tests.qualification_explicit import core
from tools.formal_projects import AXIOMS, digest, module_file, require


FIELDS = {
    "Lath.module": {"name", "imports", "declarations"},
    "Lath.target": {"name", "module", "levelParams", "instances", "statement", "typeExpr",
                    "typeDependencies", "proofDependencies", "axioms"},
    "Lath.dependency": {"name", "module", "kind", "dependencies"},
}
KINDS = {"theorem", "def", "opaque", "axiom", "quot", "ctor", "inductive", "rec"}


def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, allow_nan=False,
                       separators=(",", ":")) + "\n").encode()


def names(xs, *, unique=True):
    return (isinstance(xs, list) and all(isinstance(x, str) and x.strip() for x in xs)
            and (not unique or len(xs) == len(set(xs))))


def read_records(stream):
    groups = {tag: {} for tag in FIELDS}
    for line in stream:
        tag, data = line.split(" ", 1)
        record = json.loads(data)
        require(tag in groups and isinstance(record, dict) and set(record) == FIELDS[tag],
                f"Unexpected inspection record {tag}")
        name = record["name"]
        require(names([name]) and name not in groups[tag], f"Duplicate or unnamed {tag}")
        if "module" in record:
            require(names([record["module"]]), f"Missing owner {name}")
        for field in ("imports", "declarations", "levelParams", "typeDependencies",
                      "proofDependencies", "axioms", "dependencies"):
            if field in record:
                require(names(record[field], unique=field != "imports"), f"Invalid {field} {name}")
        groups[tag][name] = record
    return tuple(groups.values())


def explicit_tree(graph):
    """Read the binders and explicit operands. The separate Core digest keeps all implicits."""
    nodes = graph["nodes"]

    def visit(i):
        node = nodes[i]
        kind = node["kind"]
        if kind == "app":
            args = []
            while nodes[i]["kind"] == "app":
                app = nodes[i]
                if app["binderInfo"] == "Lean.BinderInfo.default":
                    args.append(visit(app["argument"]))
                i = app["function"]
            return [visit(i), *reversed(args)]
        if kind in ("lambda", "forall"):
            return [kind, visit(node["domain"]), visit(node["body"])]
        if kind == "bvar":
            return node["index"]
        if kind == "nat":
            return ["nat", node["value"]]
        require(kind == "const", f"Unexpected statement operand {kind}")
        return node["name"]

    return visit(graph["root"])


def inspect_type(target):
    graph = target["typeExpr"]
    dependencies = set()
    require(names([target["statement"]]) and _valid_graph(
        graph, target["levelParams"], target["instances"], dependencies
    ), f"Malformed type {target['name']}")
    dependencies.update(n["name"] for n in graph["nodes"] if n["kind"] == "proj")
    require(set(target["typeDependencies"]) == dependencies, "Wrong type dependencies")
    return {
        "levelParams": target["levelParams"],
        "core": core(graph, set(target["instances"])),
        "nodes": len(graph["nodes"]),
        "instances": len(target["instances"]),
        "statement": target["statement"],
    }


def closure(graph, start):
    pending = [start]
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            require(name in graph, f"Missing dependency {name}")
            seen.add(name)
            pending.extend(graph[name]["dependencies"])
    return seen


def checksum(entries, selected):
    # Frame records individually. This stays linear in the size of the graph.
    h = sha256()
    for n in sorted(selected):
        h.update(entries[n])
    return h.hexdigest()


def proof_boundary(graph, targets, helpers):
    """Hold all paths outside separately checked supporting proofs fixed.

    The full graph still goes through reconcile. For this extra comparison,
    stop only at the named helper theorems. In particular, do not erase a
    dependency of a helper if any other path also leads to that dependency.
    """
    require(helpers and set(helpers).isdisjoint(targets)
            and len(set(helpers)) == len(helpers), "Invalid supporting inventory")
    boundary = graph.copy()
    for name in helpers:
        require(name in graph and graph[name]["kind"] == "theorem",
                f"Missing supporting theorem {name}")
        boundary[name] = dict(graph[name], dependencies=[])
    encoded = {name: encode(row) for name, row in boundary.items()}
    results = {}
    for name in targets:
        reached = closure(boundary, name)
        results[name] = dict(reachable=len(reached), sha256=checksum(encoded, reached),
                             helpers=sorted(reached.intersection(helpers)))
    return results


def check_headers(project, modules, challenge, headers, *, extra_imports=()):
    """Compare the compiled import graph with every screened source header.

    A module may re-export other modules without declaring any constants.
    Require it to be reachable from the entry point, independently of
    which of its declarations occur in a particular proof term.
    """
    require(not set(extra_imports).intersection(project.import_roots), "Project import listed as external")
    require(headers.keys() == modules.keys() | {project.challenge}, "Incomplete source headers")
    require(challenge["imports"] == headers[project.challenge], "Changed challenge imports")
    reached = set()
    todo = [project.solution]
    while todo:
        module = todo.pop()
        if module in reached:
            continue
        require(module in modules, f"Missing imported module {module}")
        reached.add(module)
        imports = modules[module]["imports"]
        require(imports == headers[module], f"Changed imports of {module}")
        for name in imports:
            if name in modules:
                todo.append(name)
            else:
                require(name in {"Init", "Mathlib", "Batteries.Tactic.Lemma", *extra_imports}
                        or name.startswith("Mathlib."), f"Foreign import in {module}")
    require(reached == modules.keys(), "Unimported project module")


def reconcile(project, solution, challenge, printed, *, headers=None, extra_imports=()):
    modules, claims, graph = solution
    interfaces, expected, other = challenge
    require(modules.keys() == set(project.modules), "Missing or foreign module")
    require(list(interfaces) == [project.challenge] and not other, "Invalid challenge context")
    require(tuple(claims) == tuple(expected) == tuple(printed) == project.targets,
            "Incomplete or reordered targets")
    if headers is not None:
        check_headers(project, modules, interfaces[project.challenge], headers,
                      extra_imports=extra_imports)
    owners = {}
    for m, data in modules.items():
        if headers is None:
            require(set(data["imports"]) <= modules.keys() | {"Init", "Mathlib"},
                    f"Foreign import in {m}")
            require(data["declarations"], f"Empty module {m}")
        for d in data["declarations"]:
            require(d not in owners, f"Duplicate declaration {d}")
            owners[d] = m
    challenge_module = interfaces[project.challenge]
    require(set(challenge_module["imports"]) <= {"Init", "Mathlib", *project.interfaces},
            "Challenge imports solution")
    require(set(project.targets) <= set(challenge_module["declarations"]), "Missing challenge claim")
    for name, row in graph.items():
        require(row["kind"] in KINDS and row["module"] != project.challenge,
                f"Forbidden dependency {name}")
        if name in owners or row["module"] in modules:
            require(owners.get(name) == row["module"], f"Wrong owner {name}")
    encoded = {name: encode(row) for name, row in graph.items()}
    selected, results = set(), []
    for name in project.targets:
        actual, reference = claims[name], expected[name]
        require(reference["module"] == project.challenge
                and set(reference["axioms"]) <= {*AXIOMS, "sorryAx"}
                and "sorryAx" in reference["axioms"], "Unexpected challenge axiom report")
        require(name in graph and graph[name]["kind"] == "theorem"
                and owners.get(name) == actual["module"], f"Missing theorem {name}")
        observed, wanted = inspect_type(actual), inspect_type(reference)
        require(observed["levelParams"] == wanted["levelParams"] and observed["core"] == wanted["core"],
                f"Changed statement {name}")
        direct = set(actual["typeDependencies"]) | set(actual["proofDependencies"])
        require(direct == set(graph[name]["dependencies"]), f"Wrong direct dependencies {name}")
        reached = closure(graph, name)
        selected.update(reached)
        local = reached & owners.keys()
        axioms = sorted(n for n in reached if graph[n]["kind"] == "axiom")
        require(axioms == sorted(actual["axioms"]) == sorted(printed[name])
                and set(axioms) <= set(AXIOMS), f"Unexpected axiom report {name}")
        results.append({
            "name": name, "module": actual["module"], "solution": observed, "challenge": wanted,
            "typeDependencies": actual["typeDependencies"],
            "proofDependencies": actual["proofDependencies"],
            "localProofDependencies": sorted(set(actual["proofDependencies"]) & owners.keys()),
            "transitive": len(reached), "local": len(local),
            "transitiveSHA256": checksum(encoded, reached),
            "localSHA256": checksum(encoded, local),
            "axioms": axioms, "printedAxioms": printed[name],
            "challengeAxioms": reference["axioms"],
        })
    require(selected == graph.keys(), "Unreachable dependency record")
    if headers is None:
        require({owners[d] for d in selected & owners.keys()} == modules.keys(),
                "Unreached project module")
    local = selected & owners.keys()
    return {
        "targets": results,
        "localDeclarations": len(owners), "localReachable": len(local),
        "reachable": len(selected), "graphSHA256": checksum(encoded, selected),
        "modules": {m: {"imports": row["imports"], "declarations": len(row["declarations"]),
                        "inventorySHA256": digest(encode(row)), "reachable": sorted(
                            local & set(row["declarations"]))}
                    for m, row in modules.items()},
        "challengeInventorySHA256": digest(encode(challenge_module)),
    }


def printed_axioms(project, text):
    entries = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.MULTILINE)
    require(tuple(k for k, _ in entries) == project.targets, "Incomplete #print axioms")
    return {k: v.split(", ") for k, v in entries}


def check_build(project, text):
    built = re.findall(r"\] Built (\S+) ", text)
    for name in project.import_roots:
        require(built.count(name) == 1, f"Missing fresh build {name}")
    warnings = [line for line in text.splitlines() if "declaration uses `sorry`" in line]
    require(len(warnings) == len(project.targets) and all(
        line.startswith("warning: " + module_file(project.challenge) + ":") for line in warnings
    ), "Unexpected placeholder")
    require("Build completed successfully" in text, "Missing Lake success")
    return [m for m in built if m in project.import_roots]


def check_comparator(project, text):
    """Check exact exports and both kernel verdicts, independently of exit status."""
    modules = [project.challenge, project.solution]
    require(re.findall("^Building (.+)$", text, re.MULTILINE) == modules, "Wrong Comparator build")
    exports = re.findall(r"^Exporting #\[(.+)\] from (.+)$", text, re.MULTILINE)
    require([m for _, m in exports] == modules, "Missing Comparator export")
    builtin = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind")
    suffix = tuple(("propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd "
                    "Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft "
                    "Nat.shiftRight String.ofList Char.ofNat List eagerReduce").split())
    # zeta23 pins the older exporter. It places the four string primitives
    # first and capitalizes the Nanoda acceptance line. Do not accept a
    # mixture of the two protocols, or detect the protocol from the log.
    strings = ("Nat", "String", "String.mk", "Char")
    zeta = project.tools["comparator"] == "75c730e9b6ef5c2c3b334fad7c3d51fe20624c88"
    if zeta:
        require(project.nanoda, "Missing zeta23 Nanoda check")
        builtin = strings + builtin
    else:
        suffix += strings + ("optParam", "autoParam", "semiOutParam", "outParam")
    for payload, module in exports:
        require(tuple(payload.split(", ")) == builtin + project.targets + suffix,
                f"Incomplete or changed export {module}")
    expected = ["Running Lean default kernel on solution.", "Lean default kernel accepts the solution",
                "Your solution is okay!"]
    if project.nanoda:
        kernel = "Nanoda" if zeta else "nanoda"
        expected[:0] = ["Running nanoda kernel on solution", f"{kernel} kernel accepts the solution"]
    verdicts = [s for s in text.splitlines() if s.startswith(
        ("Running ", "Lean default kernel ", "nanoda kernel ", "Nanoda kernel ", "Your solution "))]
    require(verdicts == expected, "Missing or unexpected kernel verdict")
    return {"exports": modules, "targets": project.targets, "verdicts": verdicts}
