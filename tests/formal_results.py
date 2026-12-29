"""Independent shapes and checked statement inventory of all 17 zeta23 results."""

from dataclasses import dataclass

from tests.formal_audit import explicit_tree, inspect_type, printed_axioms, reconcile
from tests.formal_candidate import Manuscript
from tests.formal_origins import effective_modules
from tests.formal_proofs import read_proofs
from tools.formal_projects import require
from tools.formal_zeta import TARGETS, fingerprint


IMPORTS = ("ChallengeDeps", "Zeta23.Unconditional", "Zeta23.FinalMult", "Zeta23.ThmD.Final",
           "Zeta23.ThmD.Mult", "Zeta23.ThmE.Final", "Zeta23.ThmE.Mult",
           "Zeta23.ThmDE.Final", "Zeta23.ThmDE.Mult")
BRIDGE = "optimumAtOne"
RESULTS = Manuscript("zeta23/Results.lath", "Solution", IMPORTS, (BRIDGE, *TARGETS))
TYPES = "600d339bfbd5a7bec440789c386d0d4add70d840578a761aa28d5f1f2cac4b4c"


@dataclass(frozen=True)
class Estimate:
    coefficient: str
    count: str
    support: str
    cumulative: bool = False
    character: bool = False


# Read off Challenge.lean in comparator order. Do not derive the bound or
# the endpoint convention from the spelling of the target or the solution.
ESTIMATES = (
    Estimate("2/3", "N0star", "thmA₁"),
    Estimate("2/3", "N0star", "thmA₀_cumulative", cumulative=True),
    Estimate("2/3", "N0simple", "thmB₀_mult"),
    Estimate("2/3", "N0simple", "thmB₀_mult_cumulative", cumulative=True),
    Estimate("5/6", "Ndist", "thmC₀_mult"),
    Estimate("5/6", "Ndist", "thmC₀_mult_cumulative", cumulative=True),
    Estimate("HD", "N0star", "ThmD.thmD₀"),
    Estimate("HD", "N0simple", "ThmD.thmD₀_simple_mult"),
    Estimate("HD", "N0simple", "ThmD.thmD₀_simple_mult_cumulative", cumulative=True),
    Estimate("GD", "Ndist", "ThmD.thmD₀_dist_mult"),
    Estimate("GD", "Ndist", "ThmD.thmD₀_dist_mult_cumulative", cumulative=True),
    Estimate("2/3", "N0starL", "ThmE.thmE_A₀", character=True),
    Estimate("2/3", "N0simpleL", "ThmE.thmE_B₀_mult", character=True),
    Estimate("5/6", "NdistL", "ThmE.thmE_C₀_mult", character=True),
    Estimate("HD", "N0starL", "ThmDE.thmE_D₀", character=True),
    Estimate("HD", "N0simpleL", "ThmDE.thmE_D₀_simple_mult", character=True),
    Estimate("GD", "NdistL", "ThmDE.thmE_D₀_dist_mult", character=True),
)


def operands(spec, *, abstract=False):
    def num(n):
        return ["OfNat.ofNat", ["nat", str(n)]]

    def div(a, b):
        return ["HDiv.hDiv", a, b]

    c = 5 if abstract else "cMT"
    coefficient = {
        "2/3": div(num(2), num(3)),
        "5/6": div(num(5), num(6)),
        "HD": ["HSub.hSub", num(2), div(num(1), c)],
        "GD": ["HSub.hSub", div(num(3), num(2)), div(["Inv.inv", c], num(2))],
    }[spec.coefficient]
    # Inside the inequality, T, epsilon and the optional character are
    # respectively one, four and seven binders away from the innermost.
    args = [num(0), 1] if spec.cumulative else [1, ["HMul.hMul", num(2), 1]]
    if spec.character:
        args.insert(0, 8 if abstract else 7)
    total = ["Nat.cast", ["NcountL" if spec.character else "Ncount", *args]]
    part = ["Nat.cast", [spec.count, *args]]
    goal = ["LE.le", ["HMul.hMul", ["HSub.hSub", coefficient, 4], total], part]
    threshold = ["forall", "Real", ["forall", ["GE.ge", 0, 1], goal]]
    estimate = ["forall", "Real", ["forall", ["GT.gt", 0, num(0)],
                                     ["Exists", ["lambda", "Real", threshold]]]]
    if spec.character and not abstract:
        estimate = ["forall", ["DirichletCharacter.IsPrimitive", 1], estimate]
        estimate = ["forall", ["LT.lt", num(1), 2], estimate]
        estimate = ["forall", ["DirichletCharacter", "Complex", 1], estimate]
        estimate = ["forall", "Nat", ["forall", ["NeZero", 0], estimate]]
    return estimate


def statements(rows):
    require(tuple(rows) == TARGETS, "Missing or reordered zeta23 targets")
    result = {}
    for name, spec in zip(TARGETS, ESTIMATES, strict=True):
        row = rows[name]
        require(row["name"] == name, "Substituted declaration")
        actual = inspect_type(row)
        shape = explicit_tree(row["typeExpr"])
        require(shape == operands(spec), f"Changed count, bound or quantifier for {name}")
        result[name] = dict(**actual, operands=shape)
    require(fingerprint([r["core"] for r in result.values()]) == TYPES,
            "Changed zeta23 Core statements")
    return result


def proof_shape(spec):
    """Check explicit operands all the way to the supporting theorem."""
    support = "Zeta23." + spec.support
    if spec.support == "thmA₁":
        return [support, "Zeta23.zetaEF"]
    body = [support, 1, 0] if spec.character else support
    if spec.coefficient in ("HD", "GD"):
        # The congruence motive abstracts over cMT. Under that additional
        # lambda, c has index five and the character moves from seven to eight.
        motive = ["lambda", "Real", operands(spec, abstract=True)]
        body = ["Eq.mp", ["congrArg", motive, BRIDGE], body]
    if spec.character:
        domains = ("Nat", ["NeZero", 0], ["DirichletCharacter", "Complex", 1],
                   ["LT.lt", ["OfNat.ofNat", ["nat", "1"]], 2],
                   ["DirichletCharacter.IsPrimitive", 1])
        for domain in reversed(domains):
            body = ["lambda", domain, body]
    return body


def proof_record(row):
    return dict(operands=explicit_tree(row["bodyExpr"]), dependencies=row["proofDependencies"],
                statement=explicit_tree(row["typeExpr"]))


def evidence(stream, audit, graph, library):
    """Record the first upstream theorems along each branch of the new proofs."""
    proofs = read_proofs(stream, RESULTS.claims, spine=True, details=proof_record)
    bridge, *entries = proofs
    one = ["OfNat.ofNat", ["nat", "1"]]
    tangent = "Zeta23.ThmD.cStar_eq_tan_form"
    require(bridge["details"]["statement"] == ["Eq", ["Zeta23.ThmD.cStar", one], "cMT"]
            and bridge["application"]["head"] == tangent
            and len(bridge["application"]["arguments"]) == 2
            and {tangent, "zero_le_one", "le_rfl"} <= set(bridge["details"]["dependencies"]),
            "Changed specialization of the tangent formula")

    def upstream(dependencies):
        return {n for n in dependencies if graph[n]["module"] in library
                and graph[n]["kind"] == "theorem"}

    require(upstream(bridge["details"]["dependencies"]) == {tangent}, "Foreign bridge proof")
    frontier = {}
    for proof, entry, spec in zip(entries, audit["targets"], ESTIMATES, strict=True):
        name = entry["name"]
        require(proof["name"] == name and proof["type"]["core"] == entry["challenge"]["core"]
                and proof["details"]["statement"] == operands(spec)
                and proof["details"]["operands"] == proof_shape(spec),
                f"Changed evidence for {name}")
        require(sorted(proof["axioms"]) == entry["axioms"]
                and proof["details"]["dependencies"] == entry["proofDependencies"],
                f"Inconsistent checked dependencies of {name}")
        expected = {"Zeta23." + spec.support}
        if name == TARGETS[0]:
            expected.add("Zeta23.zetaEF")
        require(upstream(entry["proofDependencies"]) == expected, f"Foreign support for {name}")
        transport = spec.coefficient in ("HD", "GD")
        require((BRIDGE in entry["proofDependencies"]) == transport, f"Changed transport in {name}")
        if transport:
            expected.add(tangent)
        frontier[name] = {n: graph[n]["module"] for n in sorted(expected)}
    return proofs, frontier


def audit_results(project, headers, path, actual, challenge, text):
    raw, claims, graph = actual
    require(raw[project.solution]["declarations"] == sorted(RESULTS.claims),
            "Unexpected Solution declarations")
    expected, observed = statements(challenge[1]), statements(claims)
    with (path / "LathOrigins.jsonl").open(encoding="utf-8") as stream:
        modules, origins = effective_modules(raw, stream, RESULTS.claims, graph)
    audit = reconcile(project, (modules, claims, graph), challenge, printed_axioms(project, text),
                      headers=headers)
    with (path / "LathProofs.jsonl").open(encoding="utf-8") as stream:
        proofs, frontier = evidence(stream, audit, graph, set(project.library))
    print("  matched", len(expected), "targets and", len(proofs), "proof bodies", flush=True)
    print("  reachable", audit["reachable"], "local", audit["localReachable"],
          "origins", origins["owned"], "copies", len(origins["copies"]), flush=True)
    return dict(audit=audit, challenge=expected, observed=observed, proofs=proofs,
                upstreamProofs=frontier, origins=origins)
