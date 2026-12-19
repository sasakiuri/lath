"""Hand-written project identities, dependencies and Lean originals for public section C."""

from dataclasses import dataclass
from hashlib import sha256
import json
import mmap

from benchmarks import public_project
from tests.qualification_modules import unique
from tools.specification import parse


INPUTS = "d4ff62cf066c99d49665a9a21263b5e5fbfdbcbd55b2c41f0a0ddf9f82ed7bbb"
FAMILIES = (
    ("logic", "(Q : Prop) (h : Q) : Q := h"),
    ("sets", "(S T : Set ℝ) : S ⊆ S ∪ T := fun ⦃_z⦄ h => Or.inl h"),
    ("natural", ": ∀ k : ℕ, k = k := fun k => (rfl : k = k)"),
    ("algebra", "(a b : ℝ) (e : a = b) : b = a := Eq.symm e"),
    ("analysis", "(y : ℝ) : y < y + 1 := lt_add_one y"),
)


def pinned():
    if sha256(json.dumps(public_project.inventory(), sort_keys=True).encode()).hexdigest() != INPUTS:
        raise ValueError("Changed public project")
    return public_project.project()


def parent(module, position, changed):
    if position == 7 and module == 3:
        return 2
    if position != 2 or module == 0 or module == changed:
        return None
    if module in (1, 2):
        return 0
    if module == 3:
        return 1
    return 3 if module < 10 or module % 10 == 0 else module // 10 * 10


@dataclass(frozen=True)
class Claim:
    name: str
    identifier: str
    path: str
    revision: str
    span: tuple[int, int]
    piece: str
    lean_name: str
    original: str
    direct: tuple[int, ...]
    closure: tuple[int, ...]


def catalog(files, order, *, changed=None):
    rows = []
    for i, (unit, path) in enumerate(order):
        text = files[path]
        raw = text.encode()
        revision = sha256(raw).hexdigest()
        matches = [n for n in parse(text).children if n.kind == "item"]
        if len(matches) != 20:
            raise ValueError("Missing project declarations")
        for j, match in enumerate(matches):
            domain, body = FAMILIES[j % 5]
            name = f"{domain}{i:02d}_{j//5}"
            piece = raw[match.start:match.end].decode()
            if not piece.startswith(f"lemma {name}\n") or not piece.endswith("end\n"):
                raise ValueError("Changed declaration order")
            upstream = parent(i, j, changed)
            lean = f"LathPaper0XDecl{len(rows)}"
            piece = piece.replace(f"lemma {name}", f"lemma {lean}", 1)
            direct = closure = ()
            if upstream is not None:
                index = 20 * upstream + 2
                earlier = rows[index]
                direct = (index,)
                closure = (*earlier.closure, index)
                module = order[upstream][0].removeprefix("Study.")
                citation = f"by {module}.{earlier.name}"
                if piece.count(citation) != 1:
                    raise ValueError("Wrong proof dependency")
                piece = piece.replace(citation, "by " + earlier.lean_name)
                body = f": ∀ k : ℕ, k = k := {earlier.lean_name}"
            rows.append(Claim(name, f"{unit}.{name}", path, revision, (match.start, match.end), piece,
                              lean, f"theorem {lean} {body}", direct, closure))
    return rows


def originals(rows):
    """At most 100 new declarations plus all their actual prerequisites per request."""
    for start in range(0, len(rows), 100):
        targets = range(start, min(start + 100, len(rows)))
        needed = set(targets)
        for index in targets:
            needed.update(rows[index].closure)
        claims = [rows[i] for i in sorted(needed)]
        code = "import Mathlib.Data.Real.Basic\n" + "".join(c.original + "\n" for c in claims)
        yield [c.lean_name for c in claims], code


def order():
    return [
        ("Base.M00", "vendor/Left/vendor/Base/M00.lath"),
        ("Left.M01", "vendor/Left/M01.lath"),
        ("Right.M02", "vendor/Right/M02.lath"),
        *((f"Study.M{i:02d}", f"M{i:02d}.lath") for i in range(3, 50)),
    ]


def independent(worker, rows, output):
    """Only the explicit mathematical families above reach the original worker."""
    from tests.qualification_derivations import mmapference
    from tests.qualification_explicit import ExplicitTests, compare_declaration

    declarations = {}
    test = ExplicitTests()
    for index, (names, code) in enumerate(originals(rows)):
        (output / f"reference-{index:02}.lean").write_bytes(code.encode())
        report = reference(worker, code, names)
        (output / f"reference-{index:02}.json").write_text(json.dumps(report, sort_keys=True) + "\n")
        if (report["unapproved"] != dict.fromkeys(names, []) or report["auxiliaries"]
                or report["diagnostics"] or [r["name"] for r in report["declarations"]] != names):
            raise ValueError("Incomplete Lean project original")
        for claim in report["declarations"]:
            name = claim["name"]
            if name in declarations:
                compare_declaration(test, declarations[name], claim)
            declarations[name] = claim
    if len(declarations) != len(rows):
        raise ValueError("Missing project originals")
    return declarations


def projection(rows, i):
    text, origins = b"", []
    for j in (*rows[i].closure, i):
        item = rows[j]
        start = len(text)
        text += item.piece.encode()
        origins.append(dict(id=item.identifier, revision=item.revision, path=item.path,
                            name=item.lean_name, source=list(item.span), assumptions=[],
                            projected=[start, len(text)]))
        text += b"\n"
    return dict(source=text.decode(), origins=origins)


def digest(value):
    if not isinstance(value, str):
        value = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                           allow_nan=False)
    return sha256(value.encode()).hexdigest()


def stages(proof, row, claim):
    name = row.lean_name
    params = dict(id=row.identifier, name=name)
    revision = proof["revision"]
    inventory = proof["audit"]["inventories"]["first"][name]
    audit = proof["audit"]["comparison"]
    endpoint = proof["first"]["result"]["declarations"][-1]
    entries = [e for e in proof["completion"]["entries"] if e["declaration"] == name]
    if (not entries or any(e["status"] != "checked" for e in entries)
            or audit["corresponds"] is not True or endpoint["name"] != name):
        raise ValueError("Unresolved obligations or wrong proof")
    return dict(
        compilation=dict(**params, revision=revision, compiled=True,
                         codeSha256=digest(proof["emission"]["code"])),
        verification=dict(**params, revision=revision, verified=True, state="verified",
                          unit=proof["unit"], statementPreserved=True, first=audit["first"],
                          second=audit["second"], coreSha256=digest(endpoint)),
        axioms=dict(**params, audited=True, dependencies=inventory["dependencies"],
                    axioms=inventory["axioms"], direct=claim["dependencies"],
                    closure=claim["closure"], premises=[]),
        obligations=dict(id=row.identifier, complete=True, checked=len(entries), open=[], holes=[]),
    )


def check_claim(test, rows, i, claim, originals, previous):
    from tests.qualification_explicit import compare_declaration

    row = rows[i]
    projected = projection(rows, i)
    dependencies = sorted(rows[j].identifier for j in row.direct)
    closure = sorted(rows[j].identifier for j in row.closure)
    if (claim["id"] != row.identifier or claim["name"] != row.name
            or claim["path"] != row.path or claim["form"] != "lemma"
            or claim["unit"] != row.identifier.rsplit(".", 1)[0] or claim["revision"] != row.revision
            or claim["source"] != list(row.span) or claim["projection"] != projected
            or claim["dependencies"] != dependencies or claim["closure"] != closure
            or claim["verified"] is not True or claim["state"] != "verified"
            or any(claim[k] != [] for k in ("diagnostics", "axioms", "holes"))):
        raise ValueError(f"Invalid projection or claim {row.identifier}")
    proof = claim["proof"]
    names = [origin["name"] for origin in projected["origins"]]
    if (proof["unit"] != row.identifier or proof["revision"] != digest(projected["source"])
            or proof["diagnostics"] or proof["completion"]["evidence"] != "checked"):
        raise ValueError("Proof not bound to projection")
    test.checked(proof, names)
    for key in ("first", "second"):
        message = proof[key]
        current = message["request"]["id"]
        if type(current) is not int or current <= previous:
            raise ValueError("Stale project evidence")
        previous = current
        for name, decl in zip(names, message["result"]["declarations"], strict=True):
            compare_declaration(test, originals[name], decl)
    return previous, stages(proof, row, claim)


# The installed CLI writes compact JSON in lexicographic key order. Decode one
# complete claim at a time, with all names supplied by the independent catalog.
# Delimiters include a literal quoted key and object opening. A quoted JSON
# string would have to escape the closing quote of that key.
PREFIX = (b'{"command":"verify","diagnostics":[],"error":null,"exitCode":0,"id":null,'
          b'"identityReason":null,"result":{"assessment":{"budget":512,"claims":{')
AFTER = b'},"diagnostics":[],"document":null,"mode":"project","receipt":{'


def read_parts(raw, identifiers, consume):
    names = sorted(identifiers)
    if not names or raw[:len(PREFIX)] != PREFIX:
        raise ValueError("Missing project claim inventory")
    offset = len(PREFIX)
    for i, name in enumerate(names):
        key = (b"," if i else b"") + json.dumps(name).encode() + b":"
        if raw[offset:offset + len(key)] != key:
            raise ValueError("Changed project claim key")
        offset += len(key)
        boundary = (b"," + json.dumps(names[i+1]).encode() + b":{" if i+1 < len(names)
                    else AFTER)
        end = raw.find(boundary, offset)
        if end < 0:
            raise ValueError("Truncated or reordered claim records")
        consume(name, json.loads(raw[offset:end], object_pairs_hook=unique))
        offset = end
    # Decode the remaining fields separately. No claim comes from this view.
    return json.loads(PREFIX + raw[offset:], object_pairs_hook=unique)


def validate(path, files, modules, rows, originals, linked):
    from tests.qualification_toolchain import ToolchainTests

    test = ToolchainTests()
    index = {r.identifier: i for i, r in enumerate(rows)}
    if len(index) != len(rows):
        raise ValueError("Duplicate project ID")
    checked = {}

    def consume(name, claim):
        i = index[name]
        last, details = check_claim(test, rows, i, claim, originals, -1)
        checked[i] = (claim["proof"]["first"]["request"]["id"], last, details)

    with path.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as raw:
        reply = read_parts(raw, index, consume)
    test.envelope(reply, "verify", 0)
    result = reply["result"]
    assessment = result["assessment"]
    snapshot = reply["snapshot"]
    revisions = {name: digest(source) for name, source in files.items() if name.endswith(".lath")}
    if (reply["error"] is not None or reply["diagnostics"] or reply["revisions"] != revisions
            or result["verified"] is not True or result["state"] != "passed"
            or assessment["version"] != 1 or assessment["mode"] != "project"
            or assessment["verified"] is not True or assessment["document"] is not None
            or assessment["unit"] or assessment["budget"] != 512 or assessment["diagnostics"]
            or assessment["snapshot"] != snapshot or assessment["revision"] != snapshot):
        raise ValueError("Invalid project verdict")
    receipt = assessment["receipt"].copy()
    if (receipt.pop("snapshot") != snapshot or digest(receipt) != snapshot
            or receipt["revisions"] != revisions or receipt["settings"]["budget"] != 512
            or receipt["settingsSha256"] != digest(receipt["settings"])
            or any(receipt[k] != linked[k] for k in ("lockSha256", "manifestSha256",
                                                    "environmentSha256", "inputs", "settings"))):
        raise ValueError("Changed project input")
    units = assessment["units"]
    if digest(units) != assessment["unitsSha256"]:
        raise ValueError("Changed project graph")
    for unit, (name, path), link in zip(units, modules, linked["modules"], strict=True):
        if (unit["name"] != name or unit["path"] != path or unit["source"] != files[path]
                or unit["link"] != link or link["revision"] != revisions[path]):
            raise ValueError("Changed module")
    if assessment["claims"] != {} or not rows or len(checked) != len(rows):
        raise ValueError("Missing project claims")
    summary = {stage: dict(passed=True, exitCode=0, count=len(rows), diagnostics=[], declarations=[])
               for stage in ("compilation", "verification", "axioms", "obligations")}
    last = -1
    for i in range(len(rows)):
        first, current, stages_by_id = checked[i]
        if first <= last:
            raise ValueError("Replayed project evidence")
        last = current
        for stage, value in stages_by_id.items():
            summary[stage]["declarations"].append(value)
    if digest(result["summary"]) != digest(summary):
        raise ValueError("Incorrect stage evidence")
    return dict(snapshot=snapshot, unitsSha256=assessment["unitsSha256"],
                claims=len(rows), lastWorkerId=last, summarySha256=digest(summary))
