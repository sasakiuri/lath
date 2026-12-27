"""Reconcile physical module inventories with Lean's selected proof origins."""

from collections import defaultdict
import json

from tests.formal_audit import encode, names
from tests.formal_reference import INSPECT
from tools.formal_projects import digest, require


def origin_driver(project):
    array = "#[" + ", ".join("`" + m for m in project.modules) + "]"
    code = INSPECT.with_name("Origins.lean").read_text().removeprefix("import Lean\n")
    return ("\n" + code + "\nset_option maxHeartbeats 800000000 in\nrun_meta do\n"
            f"  Lath.Origins.inspect {array}\n")


def effective_modules(raw, stream, targets, graph, *, external=("Mathlib", "Lean", "Init", "Batteries")):
    """Require one attested owner and account for every checked physical copy.

    The separate Lean pass rejects non-theorem copies and any discrepancy in
    levels, type, mutual group or proof term. Never infer the owner from file
    order or drop a duplicate just because it has the same name.
    """
    owners = {}
    modules = {}
    occurrences = defaultdict(list)
    copies = defaultdict(list)
    for line in stream:
        record = json.loads(line)
        require(isinstance(record, dict) and set(record) == {"module", "owned", "copies"},
                "Invalid origin record")
        m, own, pairs = record["module"], record["owned"], record["copies"]
        require(names([m]) and m in raw and m not in modules and names(own)
                and isinstance(pairs, list), "Unexpected origin module")
        seen = set(own)
        for n in own:
            require(n not in owners, f"Multiple owners of {n}")
            owners[n] = m
        for pair in pairs:
            require(names(pair) and len(pair) == 2, "Malformed copy record")
            n, owner = pair
            require(n not in seen and n not in targets and m != owner, f"Unexpected copy of {n}")
            copies[n].append((m, owner))
            seen.add(n)
        require(sorted(seen) == sorted(raw[m]["declarations"]), f"Unaccounted declarations in {m}")
        modules[m] = dict(raw[m], declarations=sorted(own))
        for n in seen:
            occurrences[n].append(m)
    require(raw.keys() == modules.keys(), "Incomplete origin inventory")
    groups = {n: sorted(ms) for n, ms in occurrences.items() if len(ms) > 1}
    shared = {}
    for n, entries in copies.items():
        owner = entries[0][1]
        require(all(o == owner for _, o in entries), f"Inconsistent origin of {n}")
        if owner in raw:
            require(owners.get(n) == owner, f"Missing original of {n}")
        else:
            require(n not in owners and any(owner.startswith(root + ".") for root in external),
                    f"Unreviewed external owner of {n}")
        if n in graph:
            require(graph[n]["module"] == owner and graph[n]["kind"] == "theorem",
                    f"Dependency disagrees with origin of {n}")
        shared[n] = dict(owner=owner, copies=sorted(m for m, _ in entries))
    require(groups.keys() <= shared.keys(), "Undocumented repeated declaration")
    return modules, dict(
        occurrences=sum(map(len, occurrences.values())), owned=len(owners), copies=shared,
        groups=len(groups), groupsSHA256=digest(encode(groups)),
    )
