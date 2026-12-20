"""Validate the Lath ledger offline and report feature milestones and release work."""

import argparse
import json
import re
import tomllib
from collections import Counter
from graphlib import CycleError, TopologicalSorter
from pathlib import Path, PureWindowsPath

ROOT = Path(__file__).resolve().parents[1]
LEDGER = "docs/milestones/tasks.toml"
FINAL = "V01"
PRIORITIES = ("P0", "P1", "P2", "Post-1.0")
DEVELOPMENT = tuple(f"v0.{i}" for i in range(1, 9))
REPRODUCTION = ("FM1", "FM2", "FM3", "FM4")
FEATURES = REPRODUCTION + tuple(f"v0.{i}" for i in range(9, 51))
PARITY_CHECKPOINTS = ("PA01", "PA02", "UX02", "EQ02")
RELEASE = "Release"
MILESTONES = (*DEVELOPMENT, *FEATURES, RELEASE, "Post-1.0")
STATUSES = (
    "Pending",
    "Ready",
    "In Progress",
    "Blocked",
    "Implemented",
    "Verified",
    "Done",
    "Deferred",
)
FIELDS = (
    "id",
    "title",
    "priority",
    "milestone",
    "dependencies",
    "status",
    "acceptance",
    "verify",
    "evidence",
    "commit",
    "issues",
    "weight",
)


def check_task(task, root):
    name = task.get("id") if isinstance(task, dict) else None
    if not isinstance(name, str) or not re.fullmatch(r"[A-Z]+[0-9]+", name):
        raise ValueError(f"Invalid task ID {name!r}")
    if extra := set(task) - set(FIELDS):
        raise ValueError(f"{name} has unexpected fields {sorted(extra)}")
    for key in FIELDS:
        if key in ("dependencies", "weight"):
            continue
        value = task.get(key)
        if not isinstance(value, str) or (
            key not in ("evidence", "commit", "issues") and not value.strip()
        ):
            raise ValueError(f"{name} requires a valid {key} string")
    for key, choices in (("priority", PRIORITIES), ("status", STATUSES), ("milestone", MILESTONES)):
        if task[key] not in choices:
            raise ValueError(f"{name} has an unknown {key} {task[key]!r}")
    if type(task.get("weight")) is not int or task["weight"] < 1:
        raise ValueError(f"{name} requires a positive integer weight")
    deps = task.get("dependencies")
    if not isinstance(deps, list) or not all(isinstance(d, str) and d for d in deps):
        raise ValueError(f"{name} requires a list of dependency IDs")
    if len(set(deps)) != len(deps):
        raise ValueError(f"{name} repeats a dependency")

    status = task["status"]
    if status == "Deferred" and task["priority"] == "P0":
        raise ValueError(f"{name} is required for release and cannot be deferred")
    if status in ("Blocked", "Deferred") and not task["issues"].strip():
        raise ValueError(f"{name} must explain its outstanding issues")
    implemented = status in ("Implemented", "Verified", "Done")
    if (implemented or task["commit"]) and not re.fullmatch("[0-9a-fA-F]{40}", task["commit"]):
        raise ValueError(f"{name} requires a full commit SHA")
    evidence = task["evidence"]
    if evidence or status in ("Verified", "Done"):
        path = Path(evidence)
        if path.is_absolute() or PureWindowsPath(evidence).anchor or ".." in path.parts:
            raise ValueError(f"{name} requires a repository-relative evidence path")
        file = (root / path).resolve()
        if not file.is_relative_to(root) or not file.is_file() or file.stat().st_size == 0:
            raise ValueError(f"{name} requires a nonempty evidence file in this repository")


def summarize(tasks):
    graph = {name: task["dependencies"] for name, task in tasks.items()}
    p0 = {name for name, task in tasks.items() if task["priority"] == "P0"}
    if FINAL not in p0 or tasks[FINAL]["milestone"] != RELEASE:
        raise ValueError(f"Expected the P0 release task {FINAL} in the release checklist")
    for name, deps in graph.items():
        status = tasks[name]["status"]
        for dep in deps:
            if dep not in tasks:
                raise ValueError(f"{name} has an unknown dependency {dep}")
            if name in p0 and dep not in p0:
                raise ValueError(f"{name} depends on optional task {dep}")
            if status not in ("Pending", "Blocked", "Deferred") and tasks[dep]["status"] != "Done":
                raise ValueError(f"{name} cannot be {status} until {dep} is Done")
    try:
        order = list(TopologicalSorter(graph).static_order())
    except CycleError as error:
        raise ValueError("Dependency cycle through " + " -> ".join(error.args[1])) from error
    development = {name for name in p0 if tasks[name]["milestone"] in DEVELOPMENT}
    for name in p0:
        if tasks[name]["milestone"] == "Post-1.0":
            raise ValueError(f"Mandatory task {name} cannot be postponed beyond release")
        if name in development and not development.issuperset(graph[name]):
            raise ValueError(f"Development task {name} depends on release qualification")
    features = {name for name, row in tasks.items() if row["milestone"] in FEATURES}
    for name in features:
        if tasks[name]["priority"] != "P2":
            raise ValueError(f"Feature task {name} must be P2")
        for dep in graph[name]:
            if dep not in development and dep not in features:
                raise ValueError(f"Feature task {name} depends on work outside development: {dep}")
    required = {FINAL}
    for name in reversed(order):
        if name in required:
            required.update(graph[name])
    if p0 != required:
        raise ValueError(f"{FINAL} does not require P0 tasks {', '.join(sorted(p0 - required))}")

    # Count every unfinished task at its full weight. Equal weights favor
    # the lexicographically first ID sequence regardless of ledger order.
    paths = {}
    for name in order:
        if name not in p0:
            continue
        if tasks[name]["status"] == "Done":
            paths[name] = (0, [])
            continue
        cost, path = min(
            (paths[d] for d in graph[name]), key=lambda p: (-p[0], p[1]), default=(0, [])
        )
        paths[name] = (cost + tasks[name]["weight"], [*path, name])

    done = {name for name, t in tasks.items() if t["status"] == "Done"}
    eligible = {
        n for n, t in tasks.items() if t["status"] == "Pending" and done.issuperset(graph[n])
    }
    ready = {name for name, t in tasks.items() if t["status"] == "Ready"}
    statuses = Counter(t["status"] for t in tasks.values())
    priorities = Counter(t["priority"] for t in tasks.values())

    def progress(names):
        return {"total": len(names), "done": len(names & done), "remaining": sorted(names - done)}

    milestones = {}
    for version in FEATURES:
        names = {name for name in features if tasks[name]["milestone"] == version}
        if names:
            milestones[version] = {
                **progress(names),
                "tasks": sorted(names),
                "actionable": sorted(names & (ready | eligible)),
            }

    return {
        "total": len(tasks),
        "by_status": {s: statuses[s] for s in STATUSES},
        "by_priority": {p: priorities[p] for p in PRIORITIES},
        "p0_done": len(p0 & done),
        "development": progress(development),
        "features": milestones,
        "release_only": progress(p0 - development),
        "actionable_p0": sorted(p0 & (ready | eligible)),
        "eligible_pending": sorted(eligible),
        "critical_path": paths[FINAL][1],
        "critical_weight": paths[FINAL][0],
    }


def load(root=ROOT):
    root = root.resolve()
    with (root / LEDGER).open("rb") as stream:
        rows = tomllib.load(stream).get("task")
    if not isinstance(rows, list) or not rows:
        raise ValueError("Expected one or more [[task]] records")
    tasks = {}
    for row in rows:
        check_task(row, root)
        if row["id"] in tasks:
            raise ValueError(f"Duplicate task ID {row['id']}")
        tasks[row["id"]] = row
    return tasks, summarize(tasks)


def feature_dependencies(tasks, target):
    """Include the target and its transitive feature prerequisites once each."""
    required = set()
    pending = [target]
    while pending:
        name = pending.pop()
        if name in required or tasks[name]["milestone"] not in FEATURES:
            continue
        required.add(name)
        pending.extend(tasks[name]["dependencies"])
    return required


def main(argv=None, *, root=ROOT):
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--json", action="store_true", help="include the summary and task records")
    output.add_argument("--dot", action="store_true", help="print all dependencies as Graphviz DOT")
    output.add_argument("--features", nargs="?", const="all", choices=("all", *FEATURES),
                        metavar="VERSION", help="show feature tasks for all milestones or one version")
    output.add_argument("--parity", action="store_true",
                        help="show Lean comparison checkpoints and available feature work")
    output.add_argument("--development", action="store_true",
                        help="require all development P0 records to be Done, without judging release")
    parser.add_argument("--task", metavar="ID", help="select one task after validating the ledger")
    args = parser.parse_args(argv)
    try:
        tasks, summary = load(root)
    except (ValueError, OSError, RuntimeError) as error:
        parser.error(str(error))
    if args.task is not None and args.task not in tasks:
        parser.error(f"Unknown task ID {args.task!r}")
    dev = summary["development"]
    release = summary["release_only"]
    if args.features:
        if args.task:
            parser.error("--features cannot select an individual task")
        for version, group in summary["features"].items():
            if args.features not in ("all", version):
                continue
            print(f"{version}    {group['done']}/{group['total']} done")
            for name in group["tasks"]:
                task = tasks[name]
                waiting = [d for d in task["dependencies"] if tasks[d]["status"] != "Done"]
                status = task["status"]
                if waiting:
                    status += " after " + ", ".join(waiting)
                print(f"  {name}  {task['title']}  [{status}]")
    elif args.parity:
        if args.task:
            parser.error("--parity describes all comparison checkpoints")
        print("Lean mathematics plan (overlapping feature counts, no proof verdict)")
        for target in PARITY_CHECKPOINTS:
            if target not in tasks or tasks[target]["milestone"] not in FEATURES:
                parser.error(f"Missing feature checkpoint {target}")
            required = feature_dependencies(tasks, target)
            done = sum(tasks[name]["status"] == "Done" for name in required)
            print(f"  {target}  {done}/{len(required)} done  {tasks[target]['title']}")
        scope = feature_dependencies(tasks, PARITY_CHECKPOINTS[-1])
        print("Ready or eligible in milestone order")
        for version, group in summary["features"].items():
            for name in group["actionable"]:
                if name in scope:
                    print(f"  {version}  {name}  {tasks[name]['title']}")
    elif args.development:
        if args.task:
            parser.error("--development checks all development milestones")
        print(f"Development ledger: {dev['done']}/{dev['total']} P0 done")
        if not dev["total"] or dev["remaining"]:
            print("Development hold:", ", ".join(dev["remaining"]) or "empty scope")
            raise SystemExit(3)
    elif args.dot:
        if args.task:
            parser.error("--dot describes the full graph and cannot select one task")
        print("digraph Lath {")
        print("  rankdir=LR")
        for name, row in sorted(tasks.items()):
            label = json.dumps(f"{name} {row['title']}", ensure_ascii=False)
            color = "blue" if name in summary["critical_path"] else "black"
            style = "solid" if row["priority"] == "P0" else "dashed"
            print(f"  {name} [label={label}, color={color}, style={style}]")
            for parent in sorted(row["dependencies"]):
                print(f"  {parent} -> {name}")
        print("}")
    elif args.json:
        ids = [args.task] if args.task else sorted(tasks)
        print(
            json.dumps({"summary": summary, "tasks": [tasks[t] for t in ids]}, ensure_ascii=False)
        )
    elif args.task:
        for key in FIELDS:
            value = tasks[args.task][key]
            print(f"{key:<14} {(', '.join(value) if isinstance(value, list) else value) or '—'}")
    else:
        p0 = summary["by_priority"]["P0"]
        for version, group in summary["features"].items():
            if group["actionable"]:
                print(f"Next feature work    {version}    {', '.join(group['actionable'])}    (--features)")
                break
        print(f"Development milestones    {dev['done']}/{dev['total']} P0 done")
        print(f"Release checklist only    {release['done']}/{release['total']} P0 done")
        print(f"All release prerequisites    {summary['p0_done']}/{p0} P0 done")
        for counts in (summary["by_priority"], summary["by_status"]):
            print("    ".join(f"{label} {count}" for label, count in counts.items()))
        print("Actionable P0   ", ", ".join(summary["actionable_p0"]) or "none")
        print("Eligible Pending", ", ".join(summary["eligible_pending"]) or "none")
        print("Remaining path  ", " -> ".join(summary["critical_path"]) or "none")
        print("Path weight     ", summary["critical_weight"])


if __name__ == "__main__":
    main()
