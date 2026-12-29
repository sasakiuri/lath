"""Independent shapes and checked statement inventory of all 17 zeta23 results."""

from dataclasses import dataclass

from tests.formal_audit import explicit_tree, inspect_type
from tests.formal_candidate import Manuscript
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


def operands(spec):
    def num(n):
        return ["OfNat.ofNat", ["nat", str(n)]]

    def div(a, b):
        return ["HDiv.hDiv", a, b]

    coefficient = {
        "2/3": div(num(2), num(3)),
        "5/6": div(num(5), num(6)),
        "HD": ["HSub.hSub", num(2), div(num(1), "cMT")],
        "GD": ["HSub.hSub", div(num(3), num(2)), div(["Inv.inv", "cMT"], num(2))],
    }[spec.coefficient]
    # Inside the inequality, T, epsilon and the optional character are
    # respectively one, four and seven binders away from the innermost.
    args = [num(0), 1] if spec.cumulative else [1, ["HMul.hMul", num(2), 1]]
    if spec.character:
        args.insert(0, 7)
    total = ["Nat.cast", ["NcountL" if spec.character else "Ncount", *args]]
    part = ["Nat.cast", [spec.count, *args]]
    goal = ["LE.le", ["HMul.hMul", ["HSub.hSub", coefficient, 4], total], part]
    threshold = ["forall", "Real", ["forall", ["GE.ge", 0, 1], goal]]
    estimate = ["forall", "Real", ["forall", ["GT.gt", 0, num(0)],
                                     ["Exists", ["lambda", "Real", threshold]]]]
    if spec.character:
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
