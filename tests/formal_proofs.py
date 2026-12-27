"""Proof-term witnesses for isolated reference and reconstructed projects.

Run as a module on a separately built, qualified reference to capture the
expected bodies. Candidate checks use the frozen evidence and never load
an original implementation of a module being replaced.
"""

import argparse
import gzip
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import tempfile

from lath.backend import _valid_graph
from tests.formal_audit import names, proof_boundary, read_records
from tests.formal_reference import INSPECT, ROOT, file_hash, objects
from tests.qualification_explicit import core
from tools.formal_projects import ANTHROPIC, AXIOMS, OPENAI, digest, environment, git, require


def checked_core(record, part):
    graph = record[part + "Expr"]
    instances = record[part + "Instances"]
    deps = set()
    require(_valid_graph(graph, record["levelParams"], instances, deps), f"Malformed {part}")
    deps.update(n["name"] for n in graph["nodes"] if n["kind"] == "proj")
    claimed = record["typeDependencies" if part == "type" else "proofDependencies"]
    require(names(claimed) and deps == set(claimed), f"Incorrect {part} edges")
    return {"core": core(graph, set(instances)), "nodes": len(graph["nodes"]),
            "instances": len(instances), "dependencies": len(deps)}


def proof_binders(record):
    """Select proof binders, without expanding motives, domains or typeclass terms.

    The full Core check above visits every edge, including those omitted
    from this human-readable view. Resolve bvars in their original context.
    """
    graph = record["bodyExpr"]
    nodes = graph["nodes"]
    descriptions = record["binders"]
    expected = [i for i, node in enumerate(nodes) if node["kind"] in ("lambda", "let")]
    require([v["node"] for v in descriptions] == expected and
            names([v["type"] for v in descriptions], unique=False), "Incomplete binder types")
    types = {v["node"]: v["type"] for v in descriptions}
    stack = [(graph["root"], ())]
    binders = {}
    seen = set()
    while stack:
        i, context = stack.pop()
        if (i, context) in seen:
            continue
        seen.add((i, context))
        n = nodes[i]
        if n["kind"] in ("lambda", "let"):
            name = n["name"].split("._@.", 1)[0]
            binders.setdefault(i, dict(name=name, node=i, kind=n["kind"], type=types[i],
                                       directUses=[], instanceUses=[]))
            stack.append((n["body"], (*context, i)))
            if n["kind"] == "let":
                stack.append((n["value"], context))
        elif n["kind"] == "app":
            stack.append((n["function"], context))
            tag = n["binderInfo"]
            argument = nodes[n["argument"]]
            if tag == "Lean.BinderInfo.default":
                stack.append((n["argument"], context))
            elif tag == "Lean.BinderInfo.instImplicit" and argument["kind"] == "bvar":
                owner = context[-1 - argument["index"]]
                binders[owner]["instanceUses"].append(i)
        elif n["kind"] == "bvar":
            binders[context[-1 - n["index"]]]["directUses"].append(i)
        elif n["kind"] == "proj":
            stack.append((n["structure"], context))
    return list(binders.values())


def summarize(row):
    require(names(row["levelParams"]) and names([row["statement"], row["proof"]]),
            "Incomplete term record")
    require(names(row["axioms"]) and set(row["axioms"]) <= set(AXIOMS), "Unapproved proof axiom")
    return {
        "name": row["name"], "levelParams": row["levelParams"],
        "type": checked_core(row, "type"), "body": checked_core(row, "body"),
        "binders": proof_binders(row), "axioms": row["axioms"],
        "statement": row["statement"], "proof": row["proof"],
    }


def application_spine(record):
    """Compare supplied operands under a common lambda prefix, including implicit evidence."""
    graph, instances = record["bodyExpr"], set(record["bodyInstances"])
    nodes = graph["nodes"]
    i = graph["root"]
    prefix = []
    while nodes[i]["kind"] == "lambda":
        prefix.append(nodes[i]["binderInfo"])
        i = nodes[i]["body"]
    args = []
    while nodes[i]["kind"] == "app":
        arg = nodes[i]["argument"]
        if nodes[i]["binderInfo"] == "Lean.BinderInfo.default":
            args.append(core(dict(graph, root=arg), instances))
        i = nodes[i]["function"]
    require(nodes[i]["kind"] == "const", "Expected a library application")
    return {"head": nodes[i]["name"], "prefix": prefix, "arguments": list(reversed(args))}


def read_proofs(stream, targets, *, spine=False, details=None):
    results = []
    for line in stream:
        label, data = line.split(" ", 1)
        require(label == "Lath.proof", "Unexpected proof record")
        record = json.loads(data)
        result = summarize(record)
        if details:
            result["details"] = details(record)
        if spine:
            result["application"] = application_spine(record)
        results.append(result)
    require(tuple(row["name"] for row in results) == tuple(targets), "Wrong proof inventory")
    return results


def inspection(source, targets, forbidden):
    """Instrument only pinned imports or an already restricted emission."""
    def array(ns):
        return "#[" + ", ".join("`" + x for x in ns) + "]"

    return ("import Lean\n" + source + "\n" + INSPECT.read_text().removeprefix("import Lean\n")
            + "\nset_option maxHeartbeats 400000000 in\nset_option pp.proofs true in\n"
            + f"run_meta do\n  Lath.Reference.inspectProofs {array(targets)} {array(forbidden)}\n")


def observe(env, source, targets, forbidden, *, label="InspectProofs", warnings=(), spine=False,
            details=None):
    """Read Lean's generated facts in an empty directory for each invocation."""
    script = inspection(source, targets, forbidden)
    with tempfile.TemporaryDirectory() as tmp:
        run = Path(tmp)
        file = run / (label + ".lean")
        file.write_text(script, encoding="utf-8")
        flags = ["--json"] if warnings else ["-DwarningAsError=true"]
        proc = subprocess.run(["lean", *flags, file.name], cwd=run, env=env,
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=600)
        require(proc.returncode == 0, f"{label} failed: " +
                (proc.stdout + proc.stderr)[-3000:].decode(errors="replace"))
        diagnostics = []
        if warnings:
            require(not proc.stderr, "Unexpected Lean output")
            for line in proc.stdout.decode().splitlines():
                item = json.loads(line)
                require(item["severity"] == "warning", "Unexpected Lean diagnostic")
                diagnostics.append((item["kind"], item["data"].strip().splitlines()[0]))
            require(tuple(diagnostics) == warnings, f"Unexpected scalar diagnostics {diagnostics}")
        raw = run / "LathProofs.jsonl"
        with raw.open(encoding="utf-8") as stream:
            entries = read_proofs(stream, targets, spine=spine, details=details)
        return {"module": label, "inspectorSHA256": file_hash(file),
                "observationsSHA256": file_hash(raw), "terms": entries,
                **({"warnings": diagnostics} if warnings else {})}


def lean_env(path, env):
    """Use only the isolated project, its external packages and the Lean prefix."""
    def query(args):
        return subprocess.check_output(args, cwd=path, env=env, timeout=180,
                                       stderr=subprocess.PIPE, text=True).strip()

    entries = query(["lake", "env", "printenv", "LEAN_PATH"]).split(os.pathsep)
    build = path / ".lake/build/lib/lean"
    prefix = Path(query(["lean", "--print-prefix"])).resolve()
    packages = (path / ".lake/packages").resolve()
    paths = []
    for entry in entries:
        require(entry, "Empty module path")
        resolved = (path / entry).resolve()
        require(resolved in (build, prefix / "lib/lean") or resolved.is_relative_to(packages),
                f"Foreign module path {resolved}")
        paths.append(str(resolved))
    require(str(build) in paths, "Missing local module search path")
    return dict(env, LEAN_PATH=os.pathsep.join(paths))


def check_baseline(project, baseline):
    require(baseline["task"] == project.task and baseline["lock"] == project.manifest
            and baseline["upstream"] == project.revision, "Wrong reference report")
    require(tuple(t["name"] for t in baseline["audit"]["targets"]) == project.targets,
            "Wrong reference inventory")


def support_record(project, baseline, path, helpers, env):
    """Recover the qualified graph, then inspect only the named helper bodies."""
    [command] = [c for c in baseline["commands"] if c["argv"][-1] == "LathAudit.lean"]
    raw = gzip.decompress(path.read_bytes())
    require(digest(raw) == command["recordsSHA256"], "Changed reference graph")
    modules, claims, graph = read_records(StringIO(raw.decode()))
    require(tuple(claims) == project.targets, "Changed reference targets")
    boundary = proof_boundary(graph, project.targets, helpers)
    owners = {n: graph[n]["module"] for n in helpers}
    require(all(m in modules and n in modules[m]["declarations"] for n, m in owners.items()),
            "Foreign supporting theorem")
    report = observe(env, f"import {project.solution}\n", helpers, (project.challenge,))
    report.update(boundary=boundary, owners=owners, graphSHA256=digest(raw))
    # Store the identity of the checked original proof. Its pretty printer
    # output and generated arithmetic binders can be very large.
    for term in report["terms"]:
        del term["proof"], term["binders"]
    return report


def freeze(project, *, graph=None, helpers=()):
    """Only run against an existing byte-identical, qualified reference build."""
    base = ROOT / "docs/evidence" / (project.task + "-reference.json")
    baseline = json.loads(base.read_text())
    check_baseline(project, baseline)
    require("report SHA256 " + file_hash(base) in base.with_name(project.task + ".txt").read_text(),
            "Unbound reference report")
    root = Path(os.environ["LATH_FORMAL_MATH_ROOT"]).resolve(strict=True)
    path = root / project.checkout / project.directory
    env = environment(root, project)
    sources = project.inputs(root)
    require({k: digest(v) for k, v in sources.items()} == baseline["inputs"], "Foreign sources")
    require(project.packages(root, sources, env)[1] == baseline["packages"], "Foreign packages")
    require(objects(path, project.import_roots) == baseline["objects"], "Foreign reference objects")
    lean = lean_env(path, env)
    if helpers:
        report = support_record(project, baseline, graph, helpers, lean)
    else:
        report = observe(lean, f"import {project.solution}\n",
                         project.targets, (project.challenge,))
        for actual, checked in zip(report["terms"], baseline["audit"]["targets"], strict=True):
            require(actual["type"]["core"] == checked["solution"]["core"] and
                    actual["levelParams"] == checked["solution"]["levelParams"]
                    and actual["axioms"] == checked["axioms"], "Reference evidence changed")
    require(objects(path, project.import_roots) == baseline["objects"], "Changed reference objects")
    report.update(version=1, referenceSHA256=file_hash(base), upstream=project.revision,
                  lath=git(ROOT, "rev-parse", "HEAD").decode().strip(),
                  inspector=file_hash(INSPECT))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=["OA02", "RP02"])
    parser.add_argument("--graph", type=Path, help="Qualified LathAudit.jsonl.gz")
    parser.add_argument("--helper", action="append", default=[], help="Local supporting theorem")
    args = parser.parse_args()
    if bool(args.graph) != bool(args.helper):
        parser.error("Specify both --graph and --helper for supporting proofs")
    result = freeze(OPENAI if args.project == "OA02" else ANTHROPIC,
                    graph=args.graph, helpers=args.helper)
    print(json.dumps(result, indent=2, ensure_ascii=False, sort_keys=True))
