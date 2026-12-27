"""Pinned zeta23 sources and the dependency closures of its entry points."""

from dataclasses import replace
import json
from pathlib import Path

from tools.formal_projects import (ANTHROPIC, Project, Toolchain, digest, git,
                                   module_file, require, run)


IMPORTS = Path(__file__).resolve().parents[1] / "backends/lean/formal/Imports.lean"
TOOLCHAIN = Toolchain(
    "4.33.0-rc2", "d8b18978322de05a8f3dba51ef03cf5461676c17",
    "51e6992efd06126df61a496bebf8f49482a4e129", "tools33",
    (
        ("comparator", "75c730e9b6ef5c2c3b334fad7c3d51fe20624c88"),
        ("lean4export", "9fb131bb100eb32ccf6836f14e4f8328d13b6792"),
        ("landrun", "811cfff51ceaf3d9843708aa6d22e9b84ccac8b4"),
        ("nanoda", "68d5ca9db226849b41a6fff59d796ff19d0a8840"),
    ),
    ("scripts/landrun-wrapper.sh",
     "1df02453c876edf109ffbdf1b3025ecabe31fef226356f06510966504c7dafd7"),
)
TARGETS = (
    "two_thirds_on_critical_line",
    "two_thirds_on_critical_line_cumulative",
    "two_thirds_simple_on_critical_line",
    "two_thirds_simple_on_critical_line_cumulative",
    "five_sixths_distinct",
    "five_sixths_distinct_cumulative",
    "montgomery_taylor_on_critical_line",
    "montgomery_taylor_simple_on_critical_line_mult",
    "montgomery_taylor_simple_on_critical_line_mult_cumulative",
    "montgomery_taylor_distinct_mult",
    "montgomery_taylor_distinct_mult_cumulative",
    "dirichlet_two_thirds_on_critical_line",
    "dirichlet_two_thirds_simple_on_critical_line",
    "dirichlet_five_sixths_distinct",
    "dirichlet_montgomery_taylor_on_critical_line",
    "dirichlet_montgomery_taylor_simple_on_critical_line_mult",
    "dirichlet_montgomery_taylor_distinct_mult",
)
ROSTER = "e9faba2c915d9c0aeeff1a5ffd06d2ed51907a9b47170340af07630a67a35784"
HEADERS = "ef43e8abe2da65af97879b466513d77cff051eca051dd0fc7d1799a1f0939061"
INTERVAL = "3bf8fb7ce8a36b63a172736e69d616479c7c845db20a891b64ce6f8011aad8bd"
COMPLETE = "82d177b643646bb16c61b36a2a8900a277cbb884e840d483703b2ac6d5d42126"


def fingerprint(data):
    return digest(json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode())


def project(root):
    # Pin the entire development before selecting either dependency closure.
    entries = git(root / "anthropic", "ls-tree", "-rz", "--name-only",
                  ANTHROPIC.revision + ":zeta23", "--", "Zeta23").decode().split("\0")
    library = tuple(sorted(p[:-5].replace("/", ".") for p in entries if p.endswith(".lean")))
    require(len(library) == 316 and fingerprint(library) == ROSTER, "Foreign zeta23 library")
    return Project(
        "RP09", "anthropic", ANTHROPIC.revision, "zeta23",
        "1847b362e15efd927e75aa8b5442e491f998e4a3f730f9dcaca9841f2957c448",
        "comparator.json", "610d95c6c84f13b3e2238b476fe45f0b28567108f536f67a0b9ed1586a2c68f1",
        "Solution", "Challenge", TARGETS, library,
        ("lakefile.toml", "LICENSE", "NOTICE", "scripts/landrun-wrapper.sh",
         "scripts/verify-comparator.sh"), True, ("ChallengeDeps",),
        toolchain=TOOLCHAIN, library_root="Zeta23",
    )


def headers(root, upstream, files, env):
    # Parse imports with the pinned compiler without evaluating project code.
    # Inspect only the exact files already matched with their Git blobs.
    names = [module_file(m) for m in upstream.import_roots]
    path = root / upstream.checkout / upstream.directory
    require(all((path / n).read_bytes() == files[n] for n in names), "Changed upstream module")
    rows = run(["lean", "--run", str(IMPORTS), *names], path, env).decode().splitlines()
    result = {}
    for expected, line in zip(names, rows, strict=True):
        name, imports = json.loads(line)
        require(name == expected and isinstance(imports, list)
                and all(isinstance(i, str) and i for i in imports), "Invalid import header")
        result[name[:-5].replace("/", ".")] = imports
    require(fingerprint(result) == HEADERS, "Changed zeta23 import graph")
    return result


def closure(graph, start):
    selected = {}
    stack = [start]
    while stack:
        name = stack.pop()
        if name in selected:
            continue
        if name not in graph:
            require(name in {"Init", "Mathlib", "Batteries.Tactic.Lemma"}
                    or name.startswith("Mathlib."), f"Unreviewed import {name}")
            continue
        selected[name] = graph[name]
        stack.extend(graph[name])
    return selected


def select(upstream, graph, *, complete=False):
    """Keep the original Challenge and target list even for an interval-only build."""
    require(fingerprint(graph) == HEADERS, "Foreign header inventory")
    if complete:
        reached = closure(graph, upstream.solution)
        require(len(reached) == 190 and fingerprint(reached) == COMPLETE, "Changed full closure")
    else:
        reached = closure(graph, "Zeta23.Final")
        require(len(reached) == 117 and fingerprint(reached) == INTERVAL, "Changed interval closure")
    library = tuple(m for m in upstream.library if m in reached)
    selected = replace(upstream, library=library)
    require(set(selected.modules) == set(reached) | {upstream.solution, *upstream.interfaces},
            "Incomplete module selection")
    return selected
