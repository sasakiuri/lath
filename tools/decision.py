"""Read-only consistency checks for an independently reviewed private decision packet."""

import argparse
from datetime import datetime, timezone
from pathlib import Path
import re
import subprocess
import sys

from tools import evaluation_manifest as plan, rebuild, roadmap
from tools.evaluation_manifest import fields, hashes, require
from tools.qualify import ROOT, digest, encode, file_hash


# One row per gate in docs/release/v1.0.0.md. Never execute supplied commands.
GATES = {
    "G01": ("scope", "Q01 V01"),
    "G02": ("correctness", "K02 K03 C02"),
    "G03": ("test-matrix", "Q04 C02"),
    "G04": ("conversions", "T03 P03 C02"),
    "G05": ("mutations", "C02"),
    "G06": ("dependency-audits", "K03 C02"),
    "G07": ("contracts", "A01 A05 Q01"),
    "G08": ("platforms", "Q03 C01 C02"),
    "G09": ("performance", "Q02 C04"),
    "G10": ("rebuilds", "Q03 C01"),
    "G11": ("walkthrough", "Q03 C01"),
    "G12": ("licenses", "Q03 C05"),
    "G13": ("usability", "D02 Q01 C03"),
    "G14": ("audit", "C05"),
    "G15": ("decision", "V01"),
}
TOPICS = ("semantics", "translation", "trust", "provenance", "installation", "dependencies",
          "results", "rights")
ROLES = ("implementers", "scorers", "auditors", "releaseReviewers")
TRIALS = ("C01", "C02", "C03", "C04")


def pending(tasks, final=False):
    return sorted(k for k, row in tasks.items() if row["priority"] == "P0"
                  and (final or k != "V01") and row["status"] != "Done")


def scope(tasks):
    p1 = {k: v for k, v in tasks.items() if v["priority"] == "P1"}
    require(p1 and all(v["status"] in ("Done", "Deferred") and v["issues"].strip()
                       for v in p1.values()), "Missing P1 disposition")
    return digest(encode({"tasks": p1, "scope": file_hash(ROOT / "docs/release/scope.md")}))


def roster(raw, pin):
    require(digest(raw) == pin, "Missing or changed independent role inventory")
    roles = plan.canonical(raw)
    fields(roles, ROLES)
    for members in roles.values():
        require(type(members) is list and members and len(set(members)) == len(members),
                "Empty or duplicate role")
        for key in members:
            hashes({"key": key}, ["key"])
    producing = set(roles["implementers"]) | set(roles["scorers"])
    require(producing.isdisjoint(roles["auditors"] + roles["releaseReviewers"]),
            "Implementers and scorers cannot approve their own work")
    return roles


def bound(value, candidate, source):
    require(value["candidate"] == candidate and value["sourceCommit"] == source,
            "Mixed candidate or source revision")


def audit(value, candidate, source, trials):
    fields(value, ("candidate", "sourceCommit", "trials", "topics", "findings", "recommendation"))
    bound(value, candidate, source)
    fields(value["trials"], TRIALS)
    hashes(value["trials"], TRIALS)
    require(value["trials"] == trials, "Audit reviewed different trial reports")
    fields(value["topics"], TOPICS)
    hashes(value["topics"], TOPICS)
    require(value["recommendation"] == "approve", "Independent audit withheld approval")
    records = value["findings"]
    require(type(records) is list, "Unknown audit findings")
    seen = set()
    for row in records:
        fields(row, ("finding", "resolution", "status"))
        hashes(row, ("finding", "resolution"))
        require(row["finding"] not in seen and row["status"] == "resolved",
                "Duplicate or unresolved audit finding")
        seen.add(row["finding"])
    return set(value["topics"].values()) | seen | {row["resolution"] for row in records}


def timestamp(raw):
    require(type(raw) is str and raw.endswith("+00:00"), "Expected UTC time")
    value = datetime.fromisoformat(raw)
    require(value.isoformat(timespec="microseconds") == raw, "Invalid UTC time")
    return value


def coverage(tasks):
    """Read Q01's pinned task-to-gate map independently of the producer commands."""
    name = "docs/release/coverage.md"
    raw = (ROOT / name).read_bytes()
    pins = (ROOT / "docs/release/public-contracts.sha256").read_text().splitlines()
    require([line for line in pins if line.endswith("  " + name)] == [digest(raw) + "  " + name],
            "Changed Q01 coverage map")
    expected = {k for k, row in tasks.items() if row["priority"] == "P0"}
    obligations = {key: set() for key in GATES}
    seen = set()
    for line in raw.decode().splitlines():
        if not re.match(r"^\| [A-Z][0-9]{2} ", line):
            continue
        task, suite, observation, gates = (s.strip() for s in line.strip("|").split("|"))
        keys = gates.split()
        require(task in expected - seen and suite and observation and keys
                and len(keys) == len(set(keys)) and set(keys) <= GATES.keys(),
                f"Invalid coverage for {task}")
        seen.add(task)
        for key in keys:
            obligations[key].add(task)
    require(seen == expected, "Incomplete P0 coverage")
    for key, (_, producers) in GATES.items():
        require(set(producers.split()) <= obligations[key], f"Missing gate producer at {key}")
    return obligations


def task_evidence(row, tasks):
    """Each named task points to one immutable report or index across the decision."""
    found = {}
    for part in ("inputs", "outputs"):
        for name, pin in row[part].items():
            if re.fullmatch(r"[A-Z][0-9]{2}", name):
                require(name in tasks and name not in found, f"Unexpected or repeated task: {name}")
                found[name] = pin
    return found


def gates(reports, candidate, source, tasks):
    fields(reports, GATES)
    obligations = coverage(tasks)
    evidence = {}
    blobs = set()
    for key, (name, producers) in GATES.items():
        row = reports[key]
        fields(row, ("gate", "entry", "candidate", "sourceCommit", "commands", "runner",
                     "environment", "started", "finished", "inputs", "outputs", "verdict",
                     "openIssues", "reviewer"))
        bound(row, candidate, source)
        require(row["gate"] == key and row["entry"] == name, f"Substituted evidence for {key}")
        require(row["commands"] == {k: tasks[k]["verify"] for k in producers.split()},
                f"Missing or changed producer for {key}")
        require(row["verdict"] == "passed" and row["openIssues"] == [], f"Hold at {key}")
        require(timestamp(row["started"]) <= timestamp(row["finished"]) <= datetime.now(timezone.utc),
                f"Invalid chronology for {key}")
        hashes(row, ("runner", "environment", "reviewer"))
        for part in ("inputs", "outputs"):
            items = row[part]
            require(type(items) is dict and items and all(k.strip() for k in items),
                    f"Empty evidence for {key}")
            hashes(items, items)
            blobs.update(items.values())
        # G01 checks V01's prerequisites. G15 checks the actual decision materials.
        # Neither may refer to the digest of the enclosing signed decision.
        required = obligations[key] - {"V01"}
        found = task_evidence(row, required)
        require(found.keys() == required, f"Missing task evidence at {key}: {sorted(required - found.keys())}")
        for task, pin in found.items():
            require(evidence.setdefault(task, pin) == pin, f"Different evidence for {task} at {key}")
    return blobs


def private_file(folder, name):
    path = folder / name
    require(path.resolve(strict=True) == path and path.is_file() and path.stat().st_nlink == 1,
            "Invalid or linked evidence file")
    return path


def authenticated(folder, name, pin, allowed):
    require(pin, f"Missing external trust pin for {name}")
    trust = private_file(folder, f"{name}.trust.json").read_bytes()
    raw = private_file(folder, f"{name}.json").read_bytes()
    signature = private_file(folder, f"{name}.sig").read_bytes()
    doc = plan.authenticate(pin, trust, raw, signature)
    signer = plan.canonical(trust)["custodianKey"]
    require(signer in allowed, "Unapproved reviewer")
    return doc, digest(raw), signer


def verify(folder, candidate, source, pins, *, final=False):
    """Verify a signed index and referenced bytes. Never edit state or publish."""
    tasks, _ = roadmap.load()
    missing = pending(tasks, final)
    require(not missing, f"Unfinished P0 tasks: {', '.join(missing)}")
    fields(pins, ("roles", "audit", "decision"))
    hashes(pins, pins)
    hashes({"candidate": candidate}, ["candidate"])
    require(type(source) is str and re.fullmatch("[0-9a-f]{40}", source), "Invalid source revision")
    head = rebuild.revision()
    rebuild.command("git", "merge-base", "--is-ancestor", source, head)
    folder = folder.absolute()
    roles = roster(private_file(folder, "roles.json").read_bytes(), pins["roles"])
    review, review_hash, auditor = authenticated(folder, "audit", pins["audit"], roles["auditors"])
    decision, _, reviewer = authenticated(folder, "decision", pins["decision"], roles["releaseReviewers"])
    fields(decision, ("candidate", "sourceCommit", "trials", "gates", "roles", "scope", "audit",
                      "releaseNotes", "rollback", "recommendation"))
    bound(decision, candidate, source)
    require(decision["recommendation"] == "approve" and decision["roles"] == pins["roles"]
            and decision["scope"] == scope(tasks) and decision["audit"] == review_hash,
            "Missing approval or changed audit, roles or P1 disposition")
    refs = audit(review, candidate, source, decision["trials"])
    refs.update(gates(decision["gates"], candidate, source, tasks))
    refs.update(decision["trials"].values())
    hashes(decision, ("releaseNotes", "rollback"))
    for key, signer in (("G14", auditor), ("G15", reviewer)):
        require(decision["gates"][key]["reviewer"] == signer, "Different gate signer")
    for key, item in decision["gates"].items():
        evidence = task_evidence(item, tasks)
        for trial in evidence.keys() & set(TRIALS):
            require(decision["trials"][trial] == evidence[trial], f"Different trial at {key}")
    require(review_hash == decision["gates"]["G14"]["outputs"].get("C05"), "Different signed audit")
    materials = set(decision["gates"]["G15"]["outputs"].values())
    require({decision["releaseNotes"], decision["rollback"]} <= materials, "Missing decision materials")
    refs.update((decision["releaseNotes"], decision["rollback"]))
    for pin in sorted(refs):
        require(file_hash(private_file(folder, f"objects/{pin}")) == pin, "Changed evidence bytes")
    require(roadmap.load()[0] == tasks and rebuild.revision() == head, "Changed decision checkout")
    return {"checkedObjects": len(refs), "candidate": candidate, "sourceCommit": source}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--final", action="store_true", help="require V01 Done after review")
    parser.add_argument("--packet", type=Path)
    parser.add_argument("--candidate")
    parser.add_argument("--source")
    for key in ("roles", "audit", "decision"):
        parser.add_argument(f"--{key}-pin")
    args = parser.parse_args()
    tasks, _ = roadmap.load()
    if args.packet is None:
        result = {"pending": pending(tasks, args.final), "gates": list(GATES),
                  "scopeSha256": scope(tasks), "decision": "hold"}
        sys.stdout.buffer.write(encode(result))
        return 3
    pins = {k: getattr(args, k + "_pin") for k in ("roles", "audit", "decision")}
    result = verify(args.packet, args.candidate, args.source, pins, final=args.final)
    sys.stdout.buffer.write(encode(result))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"Hold: {error}")
