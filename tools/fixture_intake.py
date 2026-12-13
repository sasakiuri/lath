"""Check an optional public fixture packet without evaluating imported code."""

import os

from tools.evaluation_manifest import fields, require, verify_packet
from tools.qualify import ROOT, file_hash
from tools.spec_catalog import METHODS, SIGNATURES
from tools.specification import parse

PACKET = (
    "docs/milestones/independent/trust.json",
    "docs/milestones/independent/fixtures.json",
    "docs/milestones/independent/fixtures.sig",
)
INPUTS = (
    "docs/specification/grammar.toml", "docs/specification/language.md",
    "docs/specification/catalog.md", "docs/specification/mir.md",
    "docs/adr/0002-semantic-preservation.md", "lean-toolchain", "lake-manifest.json",
)
CHECK_INPUTS = (
    *INPUTS, "tools/fixture_intake.py", "tools/evaluation_manifest.py",
    "tools/specification.py", "tools/spec_catalog.py", "docs/milestones/independent-fixtures.md",
    "tests/qualification_fixtures.py", "tests/test_fixture_intake.py",
)
# Scope and proof judgments have side conditions beyond operator typing.
JUDGMENTS = frozenset("""
module import export visibility parameter premise quantifier boundedUniversal
boundedExistential annotation numeral constant function predicate setBuilder
lemma theorem hypothesis conjecture axiom hole dependency take inclusionIntroduction
choose obtain assume negation contradiction have proveLeft proveRight parts
directions casesDisjunction casesOrder induction implication inclusion
specialization conjunction firstConjunct secondConjunct forwardDirection
backwardDirection contradictionElimination falsity application explicitLean
automatic clearly obviously therefore since calculation unfolding display
""".split())


def required():
    return (
        JUDGMENTS
        | {"method/" + phrase for phrase in METHODS}
        | {"signature/" + "/".join((*key, typ)) for key, typ in SIGNATURES.items()}
    )


def nonempty(value):
    return isinstance(value, str) and value.strip() != ""


def labels(value):
    return type(value) is list and all(map(nonempty, value)) and len(value) == len(set(value))


def _syntax(node):
    """Compare parsed structure and spelling independently of layout and ranges."""
    spelling = "" if node.kind == "NL" else node.text
    return node.kind, spelling, tuple(map(_syntax, node.children))


def check_pair(row):
    """The positive and mutant manuscripts must both reach the intended judgment."""
    fields(row, ("id", "covers", "source", "mutation", "difference", "lean", "targets"))
    require(nonempty(row["id"]) and nonempty(row["difference"]), "Missing identity or difference")
    require(labels(row["covers"]) and row["covers"] and set(row["covers"]) <= required(),
            "Missing or unknown judgment")
    for key in ("source", "mutation", "lean"):
        require(nonempty(row[key]), f"Missing {key}")
    source = parse(row["source"])
    mutation = parse(row["mutation"])
    require(_syntax(source) != _syntax(mutation), "Control leaves the syntax unchanged")
    targets = row["targets"]
    require(type(targets) is list and targets, "Missing typed targets")
    names = []
    for target in targets:
        fields(target, ("name", "kind", "signature", "body", "structures", "dependencies"))
        require(nonempty(target["name"]) and nonempty(target["signature"]), "Empty target")
        require(target["kind"] in ("definition", "proposition"), "Unknown target kind")
        require(target["signature"] in row["lean"], "Signature absent from original Lean")
        if target["kind"] == "definition":
            require(nonempty(target["body"]) and target["body"] in row["lean"],
                    "Definition body absent from original Lean")
        else:
            require(target["body"] is None, "Unexpected proposition body")
        for field in ("structures", "dependencies"):
            require(labels(target[field]), f"Missing or duplicate {field}")
        names.append(target["name"])
    require(labels(names), "Duplicate typed target")


def validate(doc):
    fields(doc, ("version", "inputs", "authorship", "review", "pairs"))
    require(type(doc["version"]) is int and doc["version"] == 1, "Unknown fixture format")
    require(doc["inputs"] == {path: file_hash(ROOT / path) for path in INPUTS}, "Stale inputs")
    require(doc["authorship"] == "independent-direct-lean" and nonempty(doc["review"]),
            "Missing independent provenance")
    require(type(doc["pairs"]) is list and doc["pairs"], "Missing fixture pairs")
    seen, coverage = set(), set()
    for row in doc["pairs"]:
        check_pair(row)
        require(row["id"] not in seen, "Duplicate fixture ID")
        seen.add(row["id"])
        coverage.update(row["covers"])
    missing = required() - coverage
    require(not missing, f"Uncovered judgments: {sorted(missing)}")


def verify():
    pin = os.environ.get("LATH_S04_TRUST_SHA256")
    require(pin, "Missing independent reviewer trust pin")
    verify_packet(pin, PACKET, CHECK_INPUTS, validate)
