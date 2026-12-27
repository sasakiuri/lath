"""Translate both namespaces of the Nonvanishing entry point from Lath."""

from tests.formal_candidate import Manuscript, round_trip
from tools.formal_nonvanishing import EXCLUDED, ROOT, SOLUTION, TARGET, select
from tools.formal_projects import digest, module_file, require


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
