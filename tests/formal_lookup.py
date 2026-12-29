"""Public offline search examples with pinned Mathlib names and source locations."""

from hashlib import sha256
import json

from tests.formal_audit import encode
from tests.formal_reference import ROOT
from tests.formal_scalars import PREVIEW, command
from tools.formal_projects import require


PIN = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
EXAMPLES = ROOT / "docs/milestones"
SOURCE = (EXAMPLES / "Lookup.lath").read_text(encoding="utf-8")
LOGIC = "Mathlib.Logic.Basic"
SETS = "Mathlib.Data.Set.Basic"
GROUP = "Mathlib.Algebra.Group.Basic"
NAMES = ["Function.mt", "Set.mem_of_mem_of_subset", "inv_unique", "mul_left_comm"]


def query(source=SOURCE, *, budget=4, pin=PIN, expected=0, **extra):
    payload = encode({"mathlib": pin, "source": source, "budget": budget, **extra})
    return json.loads(command([PREVIEW, "library-search"], expected=expected, payload=payload))


def lookup(source=SOURCE, *, budget=4):
    reply = query(source, budget=budget)
    require(reply["format"] == "lath.library-search" and reply["version"] == 1 and
            reply["state"] == "pending" and reply["complete"] and not reply["diagnostics"] and
            reply["verified"] is False and reply["emission"] is None and
            reply["environment"]["mathlib"]["commit"] == PIN and reply["budget"] == budget,
            "Unexpected lookup success")
    mir = reply["mir"]
    require(mir["revision"] == sha256(source.encode()).hexdigest() and
            mir["extensions"]["libraryQueries"] == 1 and mir["verified"] is False,
            "Wrong lookup snapshot")
    return reply
