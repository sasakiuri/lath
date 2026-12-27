"""Relate earlier explicit Core proof receipts to the full typed inventory."""

from tests.formal_candidate import check_term
from tests.formal_emission import qualification
from tests.formal_inventory import changes
from tests.formal_proofs import observe
from tools.formal_declarations import checksum
from tools.formal_projects import ANTHROPIC, require


def path(name):
    # The five reviewed proofs use ordinary dotted names and numeric
    # components. More general quoted names need separate evidence.
    require(not any(c in name for c in "«»"), f"Ambiguous name {name}")
    return [int(p) if p.isdecimal() else p for p in name.split(".")]


def level(u):
    if u == "zero":
        return 0
    [tag] = u
    arg = u[tag]
    if tag == "param":
        return [tag, path(arg)]
    if tag == "succ":
        return [tag, level(arg)]
    require(tag in ("max", "imax"), "Unresolved universe")
    return [tag, *map(level, arg)]


def value_hash(graph):
    """Translate the independent typed reading into the inventory's structural hash.

    Run after checking Core, its operand edges and instance positions. No
    expression, name or dependency comes from the candidate inventory here.
    """
    hashes = []
    for node in graph["nodes"]:
        kind = node["kind"]
        if kind == "bvar":
            row = ["bound", node["index"]]
        elif kind == "sort":
            row = ["sort", level(node["level"])]
        elif kind == "const":
            row = ["constant", path(node["name"]), list(map(level, node["levels"]))]
        elif kind in ("lambda", "forall"):
            row = ["function" if kind == "lambda" else kind, None, node["binderInfo"],
                   hashes[node["domain"]], hashes[node["body"]]]
        elif kind == "let":
            row = ["let", None, node["nonDependent"], hashes[node["type"]],
                   hashes[node["value"]], hashes[node["body"]]]
        elif kind == "proj":
            row = ["project", path(node["name"]), node["index"], hashes[node["structure"]]]
        elif kind == "app":
            row = ["apply", hashes[node["function"]], hashes[node["argument"]]]
        elif kind in ("nat", "string"):
            row = ["natural" if kind == "nat" else kind, node["value"]]
        else:
            raise ValueError(f"Unsupported expression {kind}")
        hashes.append(checksum(row))
    return hashes[graph["root"]]


def fingerprint(row):
    return dict(type=value_hash(row["typeExpr"]), value=value_hash(row["bodyExpr"]),
                dependencies=sorted(set(row["proofDependencies"]) | set(row["typeDependencies"])))


def alternatives(project, env, generated, scalar, reference):
    task = "RP05" if project == ANTHROPIC else "OA04"
    previous = qualification(project, task)["generated"]
    expected = {scalar["name"]: scalar}
    for module, record in previous.items():
        current = generated[module]
        require(all(current[k] == record[k] for k in ("source", "emission", "imports", "targets")),
                f"Changed authored manuscript {module}")
        for term in record["evidence"]["terms"]:
            if term["name"] in changes(project):
                expected[term["name"]] = term
    require(expected.keys() == set(changes(project)), "Missing previous proof")
    receipt = observe(env, f"import {project.solution}\n", changes(project), (project.challenge,),
                      label="AlternativeProofs", details=fingerprint)
    witnesses = {}
    for term in receipt["terms"]:
        name = term["name"]
        check_term(term, expected[name])
        data = term["details"]
        require(data["type"] == reference[name]["type"], f"Wrong alternative type {name}")
        deps = set(data["dependencies"])
        witnesses[name] = dict(values=[data["value"]], local=sorted(deps & reference.keys()),
                               external=sorted(deps - reference.keys()))
    return receipt, witnesses
