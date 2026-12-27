"""Select OpenAI's zeta entry point without including its neighboring results."""

from dataclasses import replace
import json

from tools.formal_projects import OPENAI, digest, git, parsed_headers, require


ROOT = "OAI.NumberTheory.DirichletL"
SOLUTION = ROOT + ".Nonvanishing"
CHALLENGE = "ComparatorChallenges.QuasiRiemannHypothesis"
TARGET = "OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re"
CONFIG = "46ebb7edc11f69536210f502b4bcbd36bbaf3f0872c16748b6c8ce43991bf320"
ROSTER = "0a622f8d5eed4f307867434f5a5dcd1e40f40a06d03175d65edf8ca430a4f143"
HEADERS = "096e97f23a3d609075dedb29677944bb8ac900e997a24af332b92a4b943e8f6d"
REACHED = "711556b69a159b0448ce7b90e9e67e62cc59df5de73765d771467201777808b3"
EXTERNAL = {
    "Init", "Lean.Elab.Tactic.Omega", "PrimeNumberTheoremAnd.Wiener",
    "RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.Rellich",
}
EXCLUDED = {ROOT + ".Hecke." + n for n in ("ConditionalNonvanishing", "Nonvanishing")}


def fingerprint(data):
    return digest(json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode())


def project(root):
    folder = ROOT.replace(".", "/")
    entries = git(root / OPENAI.checkout, "ls-tree", "-rz", "--name-only",
                  f"{OPENAI.revision}:{OPENAI.directory}", "--", folder).decode().split("\0")
    library = tuple(sorted(p[:-5].replace("/", ".") for p in entries if p.endswith(".lean")))
    require(len(library) == 2926 and fingerprint(library) == ROSTER, "Foreign Dirichlet library")
    return replace(OPENAI, task="OA09", library=library, library_root=folder, solution=SOLUTION,
                   config=CHALLENGE.replace(".", "/") + ".json", config_hash=CONFIG,
                   challenge=CHALLENGE, targets=(TARGET,))


def closure(graph):
    """Follow all local edges. Neither the challenge nor another OAI project can be a leaf."""
    pending = [SOLUTION]
    result = {}
    while pending:
        name = pending.pop()
        if name in result:
            continue
        if name in EXTERNAL or name.startswith("Mathlib."):
            continue
        require(name.startswith(ROOT + ".") and name in graph, f"Unreviewed import {name}")
        result[name] = graph[name]
        pending.extend(graph[name])
    return result


def select(upstream, graph):
    require(upstream.solution == SOLUTION and upstream.targets == (TARGET,)
            and upstream.challenge == CHALLENGE and upstream.config_hash == CONFIG,
            "Wrong nonvanishing project")
    require(graph.get(CHALLENGE) == ["Init", "Init", "Mathlib"], "Changed challenge imports")
    reached = closure(graph)
    require(len(reached) == 2924 and fingerprint(reached) == REACHED,
            "Changed nonvanishing proof closure")
    require(set(upstream.library) - reached.keys() == EXCLUDED
            and set(graph) == set(upstream.import_roots) and fingerprint(graph) == HEADERS,
            "Changed Dirichlet headers")
    selected = replace(upstream, library=tuple(m for m in upstream.library if m in reached))
    require(set(selected.modules) == set(reached), "Incomplete module selection")
    return selected


def inventory(root, upstream, files, env):
    graph = parsed_headers(root, upstream, files, env)
    return select(upstream, graph), graph
