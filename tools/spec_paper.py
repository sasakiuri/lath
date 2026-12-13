"""Linked manuscript view for the public MIR v2 specification. Never verifies proofs."""

from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256

from tools.spec_mir import encode, export
from tools.specification import tokens


class PaperError(ValueError):
    """A diagnostic in the original UTF-8 revision."""

    def __init__(self, code, graph, origin, detail):
        self.code = code
        self.unit = graph["unit"]
        self.revision = graph["revision"]
        self.span = next(s["span"] for s in graph["syntax"] if s["id"] == origin)
        super().__init__(f"{code} at {self.unit} {self.span}: {detail}")


@dataclass(frozen=True)
class Bibliography:
    """Ordered inert records and an independently supplied project index pin."""

    name: str
    entries: tuple[tuple[str, str], ...]
    sha256: str


def _identifier(value):
    if not isinstance(value, str):
        return False
    try:
        stream = iter(tokens(value))
        first = next(stream, None)
        return first is not None and first.kind == "NAME" and next(stream, None) is None
    except ValueError:
        return False


def _index(graph, item, resource):
    def reject(code, detail):
        raise PaperError(code, graph, item["origin"], detail)

    if not isinstance(resource, Bibliography) or resource.name != item["value"]:
        reject("document.unresolved", item["value"])
    records = resource.entries
    if not isinstance(records, tuple) or not records:
        reject("document.bibliography", "Expected a nonempty entry sequence")
    index = {}
    for i, record in enumerate(records):
        if not isinstance(record, tuple) or len(record) != 2:
            reject("document.bibliography", "Expected a key and text")
        key, text = record
        if not _identifier(key) or not isinstance(text, str) or not text.strip():
            reject("document.bibliography", "Invalid citation key or empty entry")
        if key in index:
            reject("document.duplicate", key)
        index[key] = i
    if sha256(encode([1, resource.name, records])).hexdigest() != resource.sha256:
        reject("document.stale", resource.name)
    return index


def _unresolved(graph):
    """Propagate failures through displayed terms and referenced definitions."""
    invalid = {n["id"] for n in graph["nodes"]
               if n["kind"] in ("expression", "binder") and n["status"] != "resolved"}
    users = defaultdict(list)
    for edge in graph["edges"]:
        if edge["role"] in ("operand", "binds", "body", "refers"):
            users[edge["to"]].append(edge["from"])
    pending = list(invalid)
    while pending:
        for dependent in users[pending.pop()]:
            if dependent not in invalid:
                invalid.add(dependent)
                pending.append(dependent)
    return invalid


def build(source: str, *, unit="Main", bibliography: Bibliography | None = None) -> dict:
    """Read the shared document graph once. Keep its mathematical nodes and edges intact."""
    graph = export(source, unit=unit)
    if graph["errors"]:
        raise PaperError(graph["errors"][0], graph, "syntax", "Invalid manuscript")
    nodes = {n["id"]: n for n in graph["nodes"]}
    edges = {(e["from"], e["role"]): e["to"] for e in graph["edges"]
             if e["role"] in ("formula", "target")}
    tree = {"format": "lath.paper", "version": 1, "verified": False, "mir": graph,
            "items": [], "bibliography": None, "citations": []}
    unresolved = _unresolved(graph)
    roots = tree["items"]
    section = None
    children = roots
    metadata = set()
    labels = set()
    links = set()
    citations = []
    entries = {}

    def reject(row, code):
        detail = row["name"] if row["kind"] == "declaration" else row["value"]
        raise PaperError(code, graph, row["origin"], detail)

    for row in graph["nodes"]:
        if row["kind"] not in ("paper", "declaration"):
            continue
        key = row["id"]
        form = row["form"]
        value = row["name"] if row["kind"] == "declaration" else row["value"]

        if form in ("title", "author", "abstract"):
            if section is not None:
                reject(row, "document.metadata")
            if form != "author" and form in metadata:
                reject(row, "document.duplicate")
            metadata.add(form)
        elif form == "section":
            section = []
            roots.append({"id": key, "children": section})
            children = section
            continue
        elif form == "subsection":
            if section is None:
                reject(row, "document.subsection")
            children = []
            section.append({"id": key, "children": children})
            continue
        elif form == "bibliography":
            if tree["bibliography"] is not None:
                reject(row, "document.duplicate")
            entries = _index(graph, row, bibliography)
            tree["bibliography"] = {"id": key, "sha256": bibliography.sha256}
        elif form in ("reference", "cite"):
            if (form, value) in links:
                reject(row, "document.duplicate")
            links.add((form, value))
            if form == "cite":
                citations.append(row)
            elif row["status"] == "ambiguous":
                reject(row, "document.duplicate")
            elif row["status"] != "bound" or (key, "target") not in edges:
                reject(row, "document.unresolved")
        elif form == "equation" or row["kind"] == "declaration":
            if value in labels:
                reject(row, "document.duplicate")
            labels.add(value)
            if form == "equation":
                expression = nodes[edges[key, "formula"]]
                if expression["id"] in unresolved or expression["type"] != "Prop":
                    reject(row, "document.formula")
        children.append({"id": key})

    for row in citations:
        if row["value"] not in entries:
            reject(row, "document.unresolved")
        tree["citations"].append({"id": row["id"], "entry": entries[row["value"]]})
    return tree


def validate(tree, source, *, unit="Main", bibliography=None):
    """Compare a decoded tree with a fresh projection of the supplied snapshot."""
    expected = build(source, unit=unit, bibliography=bibliography)
    try:
        data = encode(tree)
    except (TypeError, RecursionError) as error:
        raise ValueError("Malformed paper tree") from error
    if data != encode(expected):
        raise ValueError("Stale or altered paper tree")
