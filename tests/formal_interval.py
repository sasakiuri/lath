"""RP09 • Inspect the independent challenge and the checked interval proof."""

from dataclasses import replace
import gzip
import shutil

from tests.formal_audit import encode, inspect_type, printed_axioms, read_records, reconcile
from tests.formal_candidate import Manuscript
from tests.formal_origins import effective_modules, origin_driver
from tests.formal_proofs import read_proofs
from tests.formal_reference import INSPECT, command, file_hash, inspect_source
from tests.qualification_explicit import core
from tools.formal_declarations import inventories
from tools.formal_projects import AXIOMS, digest, require
from tools.formal_zeta import TARGETS


INTERVAL = Manuscript("zeta23/Solution.lath", "Solution", ("ChallengeDeps", "Zeta23.Final"),
                      TARGETS[:1])
INTERVAL_TYPE = "a82c902122043dce7bda010e254255fb4c31dd136a0f17db11f68971d3dcc4b3"
CUMULATIVE_TYPE = "a56f603e5d332c0cd4a924164fe03e2c6f40fb1ea5b40ef803c53425a7892125"
DEFINITIONS = {
    "IsNontrivialZero", "zeroMult", "zerosIn", "Ncount", "Ndist", "N0star", "N0simple",
    "IsNontrivialZeroL", "zeroMultL", "zerosInL", "NcountL", "NdistL", "N0starL",
    "N0simpleL", "cMT",
}
SHARED = DEFINITIONS | {"N0star._proof_1"}
HELPER = "Zeta23.thmA₀"
PHYSICAL_GROUPS = "58489b02c1a60500a46ddc30bdba55c4009c1b63356a3625cd4930edd34ee88f"


def explicit_tree(graph):
    """Read the binders and explicit operands. The separate Core digest keeps all implicits."""
    nodes = graph["nodes"]

    def visit(i):
        node = nodes[i]
        kind = node["kind"]
        if kind == "app":
            args = []
            while nodes[i]["kind"] == "app":
                app = nodes[i]
                if app["binderInfo"] == "Lean.BinderInfo.default":
                    args.append(visit(app["argument"]))
                i = app["function"]
            return [visit(i), *reversed(args)]
        if kind in ("lambda", "forall"):
            return [kind, visit(node["domain"]), visit(node["body"])]
        if kind == "bvar":
            return node["index"]
        if kind == "nat":
            return ["nat", node["value"]]
        require(kind == "const", f"Unexpected interval operand {kind}")
        return node["name"]

    return visit(graph["root"])


def specification(*, cumulative=False):
    def number(n):
        return ["OfNat.ofNat", ["nat", str(n)]]

    # At the inequality the stack, inside first, contains the threshold
    # proof, T, the threshold, the positivity proof and epsilon.
    start, end = (number(0), 1) if cumulative else (1, ["HMul.hMul", number(2), 1])
    count = ["Nat.cast", ["Ncount", start, end]]
    distinct = ["Nat.cast", ["N0star", start, end]]
    factor = ["HSub.hSub", ["HDiv.hDiv", number(2), number(3)], 4]
    goal = ["LE.le", ["HMul.hMul", factor, count], distinct]
    large = ["forall", "Real", ["forall", ["GE.ge", 0, 1], goal]]
    threshold = ["Exists", ["lambda", "Real", large]]
    return ["forall", "Real", ["forall", ["GT.gt", 0, number(0)], threshold]]


def check_statement(row, *, cumulative=False):
    checked = inspect_type(row)
    require(checked["core"] == (CUMULATIVE_TYPE if cumulative else INTERVAL_TYPE),
            "Changed zero-counting statement")
    shape = explicit_tree(row["typeExpr"])
    require(shape == specification(cumulative=cumulative), "Wrong quantifiers, casts or interval")
    return dict(**checked, operands=shape)


def definitions(path, module, challenge):
    with path.open(encoding="utf-8") as stream:
        [group] = inventories(stream, [module])
    rows = group.inspect()
    require(group.imports == ["Init", "Init", "Mathlib"], "Foreign definition import")
    expected = SHARED | (set(TARGETS) if challenge else set())
    require(rows.keys() == expected, "Changed definition roster")
    for name in expected:
        record = rows[name]
        kind = "definition" if name in DEFINITIONS else "theorem"
        require(record["kind"] == kind and not record["partial"] and not record["unsafe"],
                f"Unexpected declaration kind {name}")
    return {k: rows[k] for k in sorted(SHARED)}


def driver(project, challenge):
    """Inspect the interface values inside each of the two disjoint environments."""
    script = inspect_source(project, challenge)
    script += "\n" + INSPECT.with_name("Declarations.lean").read_text().removeprefix("import Lean\n")
    module = "Challenge" if challenge else "ChallengeDeps"
    script += ("\nset_option maxHeartbeats 800000000 in\nrun_meta do\n"
               f"  Lath.Declarations.inspect #[`{module}]\n")
    if not challenge:
        script += origin_driver(project)
        script += (f"\n#print axioms {TARGETS[0]}\n"
                   "set_option maxHeartbeats 400000000 in\nset_option pp.proofs true in\n"
                   f"run_meta do\n  Lath.Reference.inspectProofs #[`{TARGETS[0]}, `{HELPER}] "
                   "#[`Challenge, `Statement, `Minimal.Main]\n")
    return script


def capture(project, path, env, log, output, *, challenge):
    label = "LathChallenge" if challenge else "LathAudit"
    script = path / (label + ".lean")
    script.write_text(driver(project, challenge), encoding="utf-8")
    raw = path / (label + ".jsonl")
    shared = path / "LathDeclarations.jsonl"
    observed = [raw, shared]
    if not challenge:
        observed.extend([path / "LathProofs.jsonl", path / "LathOrigins.jsonl"])
    require(not any(p.exists() for p in observed), "Stale inspection result")
    text = command(path, env, ["lake", "env", "lean", script.name], log, output)
    log[-1]["sourceSHA256"] = file_hash(script)
    log[-1]["records"] = {}
    for source in observed:
        file = label + "-" + source.name if source == shared else source.name
        log[-1]["records"][file] = file_hash(source)
        if output:
            with source.open("rb") as stream, gzip.open(output / (file + ".gz"), "xb") as dest:
                shutil.copyfileobj(stream, dest)
    with raw.open(encoding="utf-8") as stream:
        records = read_records(stream)
    module = "Challenge" if challenge else "ChallengeDeps"
    values = definitions(shared, module, challenge)
    shared.rename(path / (label + "-" + shared.name))
    return records, values, text


def proof_terms(path):
    with (path / "LathProofs.jsonl").open(encoding="utf-8") as stream:
        selected, helper = read_proofs(stream, [TARGETS[0], HELPER], spine=True)
    expected = core(dict(nodes=[dict(kind="const", name="Zeta23.zetaEF", levels=[])], root=0), set())
    require(selected["application"] == dict(head="Zeta23.thmA₁", prefix=[], arguments=[expected]),
            "Changed conditional theorem or explicit formula proof")
    require(selected["type"]["core"] == INTERVAL_TYPE and selected["body"] == helper["body"]
            and selected["application"] == helper["application"], "Wrong interval proof body")
    return selected, helper


def compare_interval(project, headers, path, env, log, output):
    """Read all 17 challenge types, then compare the interval target only."""
    other, reference, _ = capture(project, path, env, log, output, challenge=True)
    interface, claims, external = other
    require(tuple(claims) == TARGETS and not external, "Incomplete independent challenge")
    expected = check_statement(claims[TARGETS[0]])
    cumulative = check_statement(claims[TARGETS[1]], cumulative=True)
    one = replace(project, targets=TARGETS[:1])
    actual, shared, text = capture(one, path, env, log, output, challenge=False)
    require(reference == shared, "Different checked definitions in the two environments")
    require(actual[0][project.solution]["declarations"] == [TARGETS[0]], "Foreign solution claim")
    with (path / "LathOrigins.jsonl").open(encoding="utf-8") as stream:
        modules, origins = effective_modules(actual[0], stream, TARGETS, actual[2])
    require(origins["groupsSHA256"] == PHYSICAL_GROUPS, "Changed physical declaration inventory")
    print("  checked theorem copies", origins["groups"], "repeated names",
          origins["occurrences"], "occurrences", origins["owned"], "owned", flush=True)
    actual = modules, actual[1], actual[2]
    statement = check_statement(actual[1][TARGETS[0]])
    challenge = interface, {TARGETS[0]: claims[TARGETS[0]]}, external
    printed = printed_axioms(one, text)
    result = reconcile(one, actual, challenge, printed, headers=headers)
    [proof] = result["targets"]
    require(set(proof["proofDependencies"]) == {"Zeta23.thmA₁", "Zeta23.zetaEF"}
            and set(proof["axioms"]) == set(AXIOMS), "Unexpected interval evidence")
    selected, helper = proof_terms(path)
    require(sorted(selected["axioms"]) == proof["axioms"], "Different proof axiom observations")
    print("  interval", statement["core"], "cumulative", cumulative["core"], flush=True)
    print("  checked application", selected["proof"], selected["body"]["core"], flush=True)
    print("  matching declarations", len(shared), "reachable dependencies", result["reachable"],
          "local", result["localReachable"], "axioms", proof["axioms"], flush=True)
    return dict(audit=result, origins=origins, definitions=shared, definitionsSHA256=digest(encode(shared)),
                challenge=expected, cumulative=cumulative, observed=statement,
                proof=selected, helper=helper)
