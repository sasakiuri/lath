"""Inventory a public checkout and installed tree. Never open blind cases or seal a release."""

import argparse
from dataclasses import asdict
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from tools import evaluation_manifest as plan, install, qualify, rebuild, roadmap
from tools.evaluation_manifest import fields, hashes, require
from tools.qualify import ROOT, digest, encode


def ancestors(tasks, task):
    result = set()
    todo = list(tasks[task]["dependencies"])
    while todo:
        key = todo.pop()
        if key not in result:
            result.add(key)
            todo.extend(tasks[key]["dependencies"])
    return result


def public_matrix(tasks):
    """Enumerate prerequisites from the ledger. Never run a ledger string."""
    matrix = {}
    for key in sorted(ancestors(tasks, "Q04")):
        command = tasks[key]["verify"]
        row = {"command": command}
        if "tools/qualify.py" in command or key in qualify.SUITES:
            suite = qualify.SUITES.get(key)
            if suite:
                require(suite.cases and len(suite.cases) == len(set(suite.cases)),
                        f"Empty or duplicate case list for {key}")
            row["suite"] = asdict(suite) if suite else None
        matrix[key] = row
    return matrix


def source(revision):
    """Hash all tracked bytes and compare them to a clean extraction of the commit."""
    require(not rebuild.command("git", "status", "--porcelain", "--untracked-files=all"),
            "Dirty rehearsal checkout")
    with TemporaryDirectory() as temp:
        expected = rebuild.materialize(Path(temp) / "source", revision)
    for name, pin in expected.items():
        path = ROOT / name
        require(path.resolve() == path and path.is_file() and install.digest(path) == pin,
                f"Changed release input: {name}")
    require(rebuild.revision() == revision, "Changed source revision")
    return expected


def snapshot(prefix):
    revision = rebuild.revision()
    sources = source(revision)
    tasks, _ = roadmap.load()
    recipe = json.loads((ROOT / "docs/release/linux-build.json").read_bytes())
    installed = rebuild.inventory(prefix)
    for name in ("bin/lath", "SHA256SUMS"):
        require(installed[name]["sha256"] == recipe["artifacts"][name],
                f"Unpinned installed object: {name}")
    require(rebuild.revision() == revision, "Changed checkout during inventory")
    return {"sourceCommit": revision, "sources": sources, "installed": installed,
            "matrix": public_matrix(tasks), "tools": recipe["tools"], "profile": recipe["profile"],
            "dependencies": recipe["dependencies"]}


def readonly(before, after):
    require(encode(before) == encode(after), "Source, lock, suite, binary or installation changed")


def public_binaries(matrix):
    """Pin the provisioned inputs for each registered suite before running any of them."""
    suites = {key: row["suite"] for key, row in matrix.items() if row.get("suite")}
    require(suites, "Empty public suite inventory")
    artifacts = sorted({path for suite in suites.values() for path in suite["binaries"]})
    tools = sorted({name for suite in suites.values() for name in suite["executables"]})
    names = ["python", *artifacts, *tools]
    require(len(set(names)) == len(names), "Ambiguous public binary name")
    pins = qualify.binary_hashes(artifacts, tools)
    return {key: {name: pins[name] for name in ("python", *suite["binaries"], *suite["executables"])}
            for key, suite in suites.items()}


def verify_matrix(snapshot, reports, pins, initial_binaries):
    """Verify each registered report on its own provisioned revision and environment."""
    expected = {key for key, row in snapshot["matrix"].items() if "suite" in row}
    require(expected and all(snapshot["matrix"][k]["suite"] for k in expected),
            "Unregistered public prerequisite")
    fields(reports, expected)
    fields(pins, expected)
    hashes(pins, expected)
    require(snapshot["sourceCommit"] == rebuild.revision(), "Wrong public report checkout")
    readonly(snapshot["matrix"], public_matrix(roadmap.load()[0]))
    readonly(initial_binaries, public_binaries(snapshot["matrix"]))
    for key in sorted(expected):
        qualify.verify(reports[key], key, pins[key])
        manifest = plan.canonical(reports[key])["manifest"]
        require(manifest["baseCommit"] == snapshot["sourceCommit"], "Mixed source revisions")
        require(manifest["binaries"] == initial_binaries[key], f"Changed suite binaries: {key}")
    readonly(initial_binaries, public_binaries(snapshot["matrix"]))


def signed_plan(external_pin):
    """Read only public commitments after authentication. Keep the signed bytes fixed."""
    checked = []

    def validate(doc):
        plan.validate(doc)
        checked.append(doc)

    plan.verify_packet(external_pin, plan.PACKET, plan.CHECK_INPUTS, validate)
    require(len(checked) == 1, "No authenticated plan")
    return checked[0]


def identity(snapshot, manifest):
    """Construct identity inputs after rehearsal. This function confers no gate verdict."""
    require(set(manifest["platforms"]) == {"linux-x86_64"}, "Missing native platform inventory")
    installed = snapshot["installed"]
    return {
        "version": 1, "sourceCommit": snapshot["sourceCommit"],
        "sources": digest(encode(snapshot["sources"])),
        "recipe": snapshot["sources"]["docs/release/linux-build.json"],
        "compiler": installed["bin/lath"]["sha256"],
        "backend": installed["lib/lath/bin/lean"]["sha256"],
        "imports": snapshot["sources"]["crates/lath/package-imports.sha256"],
        "dependencies": digest(encode(snapshot["dependencies"])),
        "policy": digest(encode(manifest["policy"])),
        "evaluation": digest(encode(manifest)),
        "suites": digest(encode(snapshot["matrix"])),
        "payloads": {"linux-x86_64": digest(encode(installed))},
    }


def builds(snapshot, manifest, reports):
    """Cross-check two already authenticated runner statements and raw inventories."""
    require(type(reports) is list and len(reports) == 2, "Need two independent builds")
    candidate = digest(encode(identity(snapshot, manifest)))
    expected = {key: value for key, value in snapshot.items() if key != "matrix"}
    raw = (json.dumps(expected, sort_keys=True, indent=2) + "\n").encode()
    for entry in reports:
        fields(entry, ("candidate", "runner", "platform", "clean", "native", "inventory",
                       "walkthrough", "notices", "independence"))
        hashes(entry, ("runner", "inventory", "walkthrough", "notices", "independence"))
        require(entry["candidate"] == candidate and entry["platform"] == "linux-x86_64"
                and entry["clean"] is True and entry["native"] is True,
                "Wrong build identity or platform")
        require(entry["inventory"] == digest(raw), "Inventory differs from the reference tree")
    for key in ("runner", "walkthrough"):
        require(reports[0][key] != reports[1][key], f"Repeated {key}")


def inspect(prefix):
    before = snapshot(prefix)
    tasks, _ = roadmap.load()
    matrix = before["matrix"]
    summary = {
        "scope": "public inventory only", "sourceCommit": before["sourceCommit"],
        "sourceCount": len(before["sources"]), "installedCount": len(before["installed"]),
        "snapshotSha256": digest(encode(before)), "matrixSha256": digest(encode(matrix)),
        "missingSuites": [k for k, row in matrix.items() if row.get("suite", True) is None],
        "unfinished": [k for k in matrix if tasks[k]["status"] != "Done"],
        "registered": [k for k, row in matrix.items() if row.get("suite")],
        "standalone": [k for k, row in matrix.items() if "suite" not in row],
    }
    readonly(before, snapshot(prefix))
    return summary


def installation_space(installed, temporary):
    """Estimate one fresh copy, rounding each file to target allocation units."""
    info = os.statvfs(temporary)
    unit = info.f_frsize
    require(unit > 0 and installed, "Unknown allocation size or empty installation")
    blocks = 1  # installation root
    for entry in installed.values():
        blocks += (entry["size"] + unit - 1) // unit if "size" in entry else 1
    required = blocks * unit
    available = info.f_bavail * unit
    require(available >= required,
            f"Insufficient temporary space: {available} available, {required} estimated bytes")
    require(not info.f_files or info.f_favail >= len(installed) + 1, "Insufficient temporary inodes")
    return {"temporaryRoot": str(temporary), "availableBytes": available, "treeEstimate": required}


def walkthrough(prefix, task):
    """Run one reviewed installation suite without a retry or a second overlapping copy."""
    require(task in ("Q01", "A05"), "Unexpected installation suite")
    with rebuild.installation_slot() as temporary:
        before = snapshot(prefix)
        space = installation_space(before["installed"], temporary)
        print("Installation space", json.dumps(space, sort_keys=True), file=sys.stderr, flush=True)
        try:
            proc = subprocess.run([sys.executable, "tools/qualify.py", "run", task], cwd=ROOT,
                                  stdout=subprocess.PIPE, check=True)
        finally:
            readonly(before, snapshot(prefix))
        require(proc.stdout, "Missing installation suite report")
        return proc.stdout


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--walkthrough", choices=("A05", "Q01"))
    args = parser.parse_args()
    try:
        if args.walkthrough:
            sys.stdout.buffer.write(walkthrough(args.prefix, args.walkthrough))
            sys.exit(0)
        result = inspect(args.prefix)
    except (KeyError, ValueError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"Inventory failed: {exc}")
    sys.stdout.buffer.write(encode(result))
    if result["unfinished"] or result["missingSuites"]:
        sys.exit(3)
