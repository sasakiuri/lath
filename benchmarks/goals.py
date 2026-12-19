"""One public ordered inventory for local and Lean theorem retrieval."""

from dataclasses import dataclass
from hashlib import sha256
import json

from tests.search_cases import Application, Case, equality, weak


@dataclass(frozen=True)
class Query:
    case: Case
    lemma: str
    term: str

    def lean(self):
        domain = self.case.domain
        facts = "".join(f" (h{i} : {p})" for i, p in enumerate(self.case.facts))
        return ("import Mathlib.Data.Real.Basic\n"
                f"theorem query (x y z w : {domain}) (A B C : Set {domain}){facts} : "
                f"{self.case.goal} := {self.term}\n")


def goals():
    for domain in ("ℕ", "ℝ"):
        for a, b, c, d in (("x", "y", "z", "w"), ("y", "z", "w", "x"),
                           ("z", "w", "x", "y"), ("w", "x", "y", "z"),
                           ("(x * y)", "z", "w", "x")):
            for symbol, op, identity in (("+", "add", "zero"), ("*", "mul", "one")):
                n = "0" if op == "add" else "1"
                for goal, name, variables in (
                    (f"{a} {symbol} {b} = {b} {symbol} {a}", f"{op}_comm", dict(a=a, b=b)),
                    (f"{a} {symbol} {b} {symbol} {c} = {a} {symbol} ({b} {symbol} {c})",
                     f"{op}_assoc", dict(a=a, b=b, c=c)),
                    (f"{a} {symbol} {n} = {a}", f"{op}_{identity}", dict(a=a)),
                    (f"{n} {symbol} {a} = {a}", f"{identity}_{op}", dict(a=a)),
                ):
                    case = equality(domain, goal, Application(name, variables))
                    yield Query(case, name, " ".join((name, *variables.values())))
            case = weak(domain, f"{a} ≤ {a}", Application("le_refl", dict(a=a)))
            yield Query(case, "le_refl", f"le_refl {a}")
            facts = (f"{a} ≤ {b}", f"{c} ≤ {d}")
            app = Application("add_le_add", dict(a=a, b=b, c=c, d=d), facts)
            case = weak(domain, f"{a} + {c} ≤ {b} + {d}", app, facts=facts)
            yield Query(case, "add_le_add", "add_le_add h0 h1")


def inventory():
    pairs = [(q.case.source(), q.lean()) for q in goals()]
    return sha256(json.dumps(pairs, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()


INVENTORY = "7e6685043a7d75f1b11e1466bbd3760c7d04cb14ed44edf9da4760616eb4b1f7"
SOURCES = "4e26c9a9eda55bfc96672c3064e374a6a4ebcd806d45be34ce3b4bb29abe49f5"
INDEX = "58c17fad616397826eaa5ad7cf9ecb66edbd82b8de1ef6f0e70a11f78d17b147"


def sources():
    data = json.dumps([q.case.source() for q in goals()], ensure_ascii=False, separators=(",", ":")).encode()
    if sha256(data).hexdigest() != SOURCES or inventory() != INVENTORY:
        raise ValueError("Changed public goals")
    return data


def query(serial):
    if type(serial) is not int or not 0 <= serial <= 100:
        raise ValueError("Invalid query number")
    return tuple(goals())[max(0, serial - 1)]


def validate_local(result, serial):
    from tests.qualification_search import LEAN, MATHLIB, SearchTests

    case = query(serial).case
    if set(result) != {"Ok"}:
        raise ValueError("Rejected public query")
    report = result["Ok"]
    if (report["verified"] is not False or report["unit"] != "Public.Search"
            or report["revision"] != sha256(case.source().encode()).hexdigest()
            or (report["lean"], report["mathlib"]) != (LEAN, MATHLIB)
            or report["index"] != INDEX or report["goals"][0]["arguments"] != []):
        raise ValueError("Changed query or search environment")
    SearchTests().check_case(case, report)


# The displayed polymorphic hypotheses are part of a candidate too.
PREORDER = "∀ {α : Type u_1} [inst : Preorder α] "
SIGNATURES = {
    "le_refl": PREORDER + "(a : α), a ≤ a",
    "le_of_lt": PREORDER + "{a b : α}, a < b → a ≤ b",
    "le_trans": PREORDER + "{a b c : α}, a ≤ b → b ≤ c → a ≤ c",
    "add_le_add": ("∀ {α : Type u_1} [inst : Add α] [inst_1 : Preorder α] "
                   "[inst_2 : AddLeftMono α] [inst_3 : AddRightMono α] {a b c d : α},\n"
                   "  a ≤ b → c ≤ d → a + c ≤ b + d"),
    "add_comm": "∀ {G : Type u_1} [inst : AddCommMagma G] (a b : G), a + b = b + a",
    "mul_comm": "∀ {G : Type u_1} [inst : CommMagma G] (a b : G), a * b = b * a",
    "add_assoc": "∀ {G : Type u_1} [inst : AddSemigroup G] (a b c : G), a + b + c = a + (b + c)",
    "mul_assoc": "∀ {G : Type u_1} [inst : Semigroup G] (a b c : G), a * b * c = a * (b * c)",
    "add_zero": "∀ {M : Type u} [inst : AddZeroClass M] (a : M), a + 0 = a",
    "zero_add": "∀ {M : Type u} [inst : AddZeroClass M] (a : M), 0 + a = a",
    "mul_one": "∀ {M : Type u} [inst : MulOneClass M] (a : M), a * 1 = a",
    "one_mul": "∀ {M : Type u} [inst : MulOneClass M] (a : M), 1 * a = a",
}
