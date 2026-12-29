"""Translate both namespaces of the Nonvanishing entry point from Lath."""

import gzip
import shutil

from tests.formal_audit import explicit_tree, inspect_type, printed_axioms, read_records, reconcile
from tests.formal_candidate import Manuscript, round_trip
from tests.formal_origins import effective_modules, origin_driver
from tests.formal_proofs import read_proofs
from tests.formal_reference import command, file_hash, inspect_source, name_array
from tests.qualification_explicit import core
from tools.formal_nonvanishing import EXCLUDED, EXTERNAL, ROOT, SOLUTION, TARGET, select
from tools.formal_projects import AXIOMS, digest, module_file, require


IMPORTS = (ROOT + ".Foundation", ROOT + ".Detector.FinalAssemblyUnconditional")
CHARACTER_NAME = "OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re"
CHARACTER = Manuscript("DirichletL/Character.lath", SOLUTION, IMPORTS, (CHARACTER_NAME,))
ZETA = Manuscript("DirichletL/Nonvanishing.lath", SOLUTION, IMPORTS, (TARGET,))


def combine(parts):
    """Keep one common import preamble and the two complete namespace blocks."""
    header = None
    code = bytearray()
    spans = {}
    for manuscript, emission in parts:
        raw = emission["code"].encode()
        boundary = raw.index(b"\nnamespace ") + 1
        if header is None:
            header = raw[:boundary]
            code.extend(header)
        require(raw[:boundary] == header, "Different namespace imports")
        require(emission["module"] == SOLUTION and tuple(emission["imports"]) == IMPORTS
                and tuple(emission["names"]) == manuscript.claims, "Wrong namespace emission")
        require(raw.count(b"\nnamespace ") == raw.count(b"\nend ") == 1
                and raw.endswith(b"\n"), "Unbalanced namespace blocks")
        name, = manuscript.claims
        require(name not in spans, "Duplicate namespace claim")
        start = len(code)
        code.extend(raw[boundary:])
        spans[name] = [start, len(code)]
        require(header + code[start:] == raw, "Changed namespace body")
    require(list(spans) == [CHARACTER_NAME, TARGET], "Incomplete Nonvanishing module")
    return bytes(code), spans


def translate():
    parts, records = [], []
    for manuscript in (CHARACTER, ZETA):
        source = manuscript.source()
        out = manuscript.emit(source)["emission"]
        parts.append((manuscript, out))
        records.append(dict(file=manuscript.file, sourceSHA256=digest(source.encode()),
                            target=manuscript.claims[0], roundTrip=round_trip(source, out)))
    data, spans = combine(parts)
    return data, dict(module=SOLUTION, emittedSHA256=digest(data), spans=spans, parts=records)


def prepare(upstream, sources, graph):
    project = select(upstream, graph)
    require(graph[SOLUTION] == ["Init", "Init", *IMPORTS], "Wrong Nonvanishing header")
    data, generated = translate()
    require(data not in sources.values(), "Reused upstream implementation")
    original = module_file(SOLUTION)
    omitted = set(map(module_file, EXCLUDED))
    require(omitted | {original} <= sources.keys(), "Changed source selection")
    staged = {k: v for k, v in sources.items() if k not in omitted and k != original}
    staged[original] = data
    headers = {name: graph[name] for name in project.import_roots}
    return project, staged, headers, generated


ZETA_CORE = "3a4ea3f710b56a58e7c572bfacfc9b639773e09e9c188c8f4527b1a8f72958d4"
SUPPORT = "OAI.SevenEighths.ProbeFinalAssemblyUnconditional."
CLAIMS = (CHARACTER_NAME, TARGET)


def operands(*, weak=False, pole=False):
    """The independently read challenge. Variables count from the innermost binder."""
    def number(n):
        return ["OfNat.ofNat", ["nat", str(n)]]

    fraction = ["HDiv.hDiv", number(7), number(8)]
    bound = ["LE.le" if weak else "LT.lt", fraction, ["Complex.re", 0]]
    goal = ["Ne", ["riemannZeta", 2 if pole else 1], number(0)]
    if pole:
        goal = ["forall", ["Ne", 1, number(1)], goal]
    return ["forall", "Complex", ["forall", bound, goal]]


def check_statement(row):
    checked = inspect_type(row)
    require(row["name"] == TARGET and not checked["levelParams"] and checked["core"] == ZETA_CORE,
            "Changed zeta statement")
    shape = explicit_tree(row["typeExpr"])
    require(shape == operands(), "Wrong strict real-part threshold or zeta conclusion")
    return dict(**checked, operands=shape)


def driver(project, challenge):
    script = inspect_source(project, challenge)
    if not challenge:
        script += origin_driver(project, splitters=True)
        script += (f"\n#print axioms {TARGET}\n"
                   "set_option maxHeartbeats 800000000 in\nset_option pp.proofs true in\n"
                   f"run_meta do\n  Lath.Reference.inspectProofs {name_array(CLAIMS)} "
                   f"{name_array([project.challenge, *sorted(EXCLUDED)])}\n")
    return script


def capture(project, path, lean, log, output, *, challenge):
    """Run Lean directly on the screened path so Lake need not remain resident."""
    label = "LathChallenge" if challenge else "LathAudit"
    script = path / (label + ".lean")
    script.write_text(driver(project, challenge), encoding="utf-8")
    raw = script.with_suffix(".jsonl")
    observations = [raw]
    if not challenge:
        observations.extend([path / "LathOrigins.jsonl", path / "LathProofs.jsonl"])
    require(not any(p.exists() for p in observations), "Stale inspection data")
    text = command(path, lean, ["lean", script.name], log, output, timeout=7200)
    log[-1].update(sourceSHA256=file_hash(script), records={p.name: file_hash(p) for p in observations})
    if output:
        for source in observations:
            with source.open("rb") as stream, gzip.open(output / (source.name + ".gz"), "xb") as dest:
                shutil.copyfileobj(stream, dest)
    with raw.open(encoding="utf-8") as stream:
        return read_records(stream), text


def check_proofs(stream):
    proofs = read_proofs(stream, CLAIMS, spine=True)
    character, zeta = proofs
    for term, helper in zip(proofs, ("dirichlet_nonzero", "zeta_nonzero"), strict=True):
        require(term["application"]["head"] == SUPPORT + helper and set(term["axioms"]) <= set(AXIOMS),
                f"Wrong proof for {term['name']}")
    require(len(character["application"]["arguments"]) == 6, "Incomplete character application")
    args = [core(dict(nodes=[dict(kind="bvar", index=i)], root=0), set()) for i in (1, 0)]
    require(zeta["type"]["core"] == ZETA_CORE and zeta["application"] == dict(
        head=SUPPORT + "zeta_nonzero",
        prefix=["Lean.BinderInfo.implicit", "Lean.BinderInfo.default"], arguments=args,
    ), "Wrong zeta proof arguments")
    return proofs


def audit_nonvanishing(project, headers, path, actual, challenge, text):
    raw, claims, graph = actual
    require(set(raw[SOLUTION]["declarations"]) == set(CLAIMS), "Changed Nonvanishing contents")
    expected = check_statement(challenge[1][TARGET])
    observed = check_statement(claims[TARGET])
    with (path / "LathOrigins.jsonl").open(encoding="utf-8") as stream:
        modules, origins = effective_modules(raw, stream, CLAIMS, graph, splitters=True,
                                             external=("Mathlib", "Init", "Lean", "Batteries",
                                                       "PrimeNumberTheoremAnd", "RellichKondrachov"))
    result = reconcile(project, (modules, claims, graph), challenge, printed_axioms(project, text),
                       headers=headers, extra_imports=EXTERNAL)
    with (path / "LathProofs.jsonl").open(encoding="utf-8") as stream:
        proofs = check_proofs(stream)
    [entry] = result["targets"]
    require(entry["localProofDependencies"] == [SUPPORT + "zeta_nonzero"]
            and sorted(proofs[1]["axioms"]) == entry["axioms"], "Unexpected zeta evidence")
    print("  zeta", observed["statement"], observed["core"], flush=True)
    print("  dependencies", result["reachable"], "local", result["localReachable"],
          "axioms", entry["axioms"], "copies", len(origins["copies"]), flush=True)
    print("  checked private splitter pairs", len(origins["splitters"]), flush=True)
    return dict(audit=result, challenge=expected, observed=observed, origins=origins, proofs=proofs)
