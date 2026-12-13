"""Compare explicit reasons with automatic completion on the same proof steps."""

import json
import platform
from statistics import median
from time import perf_counter_ns

from lath.check import analyze, materialize, naturalize
from lath.editor import inspect_step, replace_step
from lath.rules import DEFAULT_BUDGET
from lath.syntax import parse, render
from lath.verify import ROOT, axiom_delta, roundtrip, verify

REPEATS = 11
EXAMPLE_NAMES = ("successor", "larger", "strict_bound", "split_bound", "step_bound")
FIXTURES = ROOT / "benchmarks" / "fixtures" / "explicit"


def sources() -> list[str]:
    # Exact examples from 8c54210. Public examples can evolve independently.
    # The only definition, bump, must precede every theorem in the Lean batch.
    texts = [(FIXTURES / f"{name}.lath").read_bytes().decode() for name in EXAMPLE_NAMES]
    for name, variables, goal, reason in [
        ("swap_add", "a, b", "a + b = b + a", "add_comm a b"),
        ("group_mul", "a, b, c", "a * b * c = a * (b * c)", "mul_assoc a b c"),
        ("expand_square", "x", "x ^ 2 = x * x", "pow_two x"),
        ("distribute", "x, y, z", "x * (y + z) = x * y + x * z", "mul_add x y z"),
    ]:
        texts.append(
            f"theorem {name}\n  let {variables} ∈ ℝ\n  show {goal}\nproof\n"
            f"  calc\n    {goal}  by {reason}\nend\n"
        )
    texts.append(
        """theorem join_strict
  let a, b, c ∈ ℝ
  assume p : a < b
  assume q : b < c
  show a < c
proof
  calc
    a < c  by lt_trans p q
end
"""
    )
    return texts


def measure(text: str) -> tuple[dict, int]:
    """Warm up once, then time only parsing and local analysis."""
    report = analyze(parse(text), text)
    samples = []
    for _ in range(REPEATS):
        start = perf_counter_ns()
        analyze(parse(text), text)
        samples.append(perf_counter_ns() - start)
    return report, int(median(samples))


def mask(text: str, reason: str, line: int | None = None) -> str:
    """Replace only reason spans, retaining comments and elided left sides."""
    lines = text.split("\n")
    for theorem in parse(text):
        for step in theorem.steps:
            if line is None or line == step.line:
                old = lines[step.line - 1]
                code = old.partition("--")[0].rstrip()
                prefix, marker, _ = code.rpartition(" by ")
                if not marker:
                    raise ValueError(f"Missing reason at line {step.line}")
                lines[step.line - 1] = prefix + marker + reason + old[len(code) :]
    return "\n".join(lines)


def counts(text: str, steps: list[dict]) -> dict:
    (theorem,) = parse(text)
    # Count what the author typed, even if analysis expands an automatic term.
    reasons = [step.reason for step in theorem.steps]
    heads = [reason.split()[0] for reason in reasons]
    return {
        "characters": len(text),
        "longestLine": max(map(len, text.splitlines())),
        "reasonCharacters": sum(map(len, reasons)),
        "namedLemmaUses": sum(
            head not in {"rfl", "auto"} and head not in s["assumptions"]
            for head, s in zip(heads, steps, strict=True)
        ),
        "localFactUses": sum(
            head in s["assumptions"] for head, s in zip(heads, steps, strict=True)
        ),
        "reflexivityUses": heads.count("rfl"),
        "autoUses": heads.count("auto"),
    }


def probe(text: str, automatic: str) -> dict:
    before, explicit_ns = measure(text)
    after, auto_ns = measure(automatic)
    (original,) = before["declarations"]
    (completed,) = after["declarations"]
    steps, new_steps = original["steps"], completed["steps"]
    name = original["name"]
    found = exact = top = isolated = retained = work = 0
    proofs = []
    for step, new in zip(steps, new_steps, strict=True):
        completion = new.get("completion", {})
        proofs.append(completion.get("term"))
        found += completion.get("status") == "found"
        work += completion.get("work", 0)
        retained += step["goal"] == new["goal"] and step.get("branch") == new.get("branch")
        # Withhold a single reason. Search independently of the automatic proof.
        hole = mask(text, "?missing", step["line"])
        hits = inspect_step(hole, name, "?missing", search=True)["candidates"]
        full = [hit["reference"] for hit in hits if not hit["remaining"]]
        exact += step["reason"] in full
        top += bool(full) and full[0] == step["reason"]
        replacement = automatic.splitlines()[step["line"] - 1].partition("--")[0].strip()
        edited = replace_step(hole, name, "?missing", replacement)
        isolated += edited == mask(text, "auto", step["line"])
    return {
        "name": name,
        "steps": len(steps),
        "explicit": {**counts(text, steps), "medianLocalNs": explicit_ns},
        "automatic": {**counts(automatic, new_steps), "medianLocalNs": auto_ns},
        "searchWork": work,
        "proposedTerms": proofs,
        "found": found,
        "sameGoalAndBranch": retained,
        "exactReasonInCompleteHits": exact,
        "firstCompleteHitExact": top,
        "isolatedEdits": isolated,
    }


def negative_controls() -> dict:
    """Only the expected open obligation counts as a rejection, never a tool outage."""
    cases = {}
    for name, goal in (
        ("impossible", "x < x"),
        ("zeroBudget", "x + y = y + x"),
        ("missingAssumption", "x < x + y"),
        ("invalidSince", "x < x + 1"),
    ):
        proof = f"clearly {goal}"
        if name == "invalidSince":
            proof = f"since 0 < 0\n    {goal}\n  therefore {goal}"
        text = f"theorem {name}\n  let x, y ∈ ℝ\n  show {goal}\nproof\n  {proof}\nend\n"
        limit = 0 if name == "zeroBudget" else DEFAULT_BUDGET
        report = verify(text, budget=limit)
        codes = [d["code"] for d in report["diagnostics"]]
        expected = "proof.search_limit" if limit == 0 else "proof.unresolved"
        cases[name] = {
            "goal": goal,
            "verified": report["verified"],
            "diagnostics": codes,
            "passed": (
                not report["verified"]
                and report["lean"]["status"] == "not_run"
                and codes == [expected]
                and len(report["obligations"]) == 1
            ),
        }
    return {
        "rejectedAsExpected": [sum(c["passed"] for c in cases.values()), len(cases)],
        "cases": cases,
    }


def summarize_trip(trip: dict) -> dict:
    """Compare each ordered proof after automatic steps have been materialized."""
    summary = {key: value for key, value in trip.items() if key not in ("before", "after")}
    codes = [(trip[key] or {}).get("generatedLean") for key in ("before", "after")]
    summary["theoremProofsPreserved"] = None
    if all(codes):
        start, finish = (parse(code, lean=True) for code in codes)
        summary["theoremProofsPreserved"] = [
            sum(left == right for left, right in zip(start, finish)),
            len(start),
        ]
    return summary


def imported_names(code: str) -> dict:
    """Credit hidden references only when the explicit proof can be recovered."""
    original = parse(code, lean=True)
    natural = parse(render(naturalize(original)))
    restored = materialize(natural)
    uses = removed = 0
    earlier = set()
    for theorem, converted, explicit, info in zip(
        original, natural, restored, analyze(original)["declarations"], strict=True
    ):
        exact = original.definitions == restored.definitions and theorem == explicit
        for step, new, context in zip(theorem.steps, converted.steps, info["steps"], strict=True):
            head = step.reason.split()[0]
            if head != "rfl" and head not in earlier and head not in context["assumptions"]:
                uses += 1
                removed += exact and new.needs_proof
        earlier.add(theorem.claim.name)
    return {"hiddenLemmaUses": [removed, uses], "remainingLemmaUses": uses - removed}


def compact_lean(report: dict) -> dict:
    return {k: v for k, v in report["lean"].items() if k not in ("expanded", "expansions")}


def run(texts: list[str]) -> dict:
    automatic = [mask(text, "auto") for text in texts]
    rows = [probe(text, auto) for text, auto in zip(texts, automatic, strict=True)]
    original, edited = "\n".join(texts), "\n".join(automatic)
    explicit = roundtrip(original)
    baseline = explicit["before"]
    lean_source = render(parse(original), lean=True)
    reverse = roundtrip(lean_source, lean=True)
    result = verify(edited, against=original)
    trip = roundtrip(edited)
    negatives = negative_controls()
    steps = sum(row["steps"] for row in rows)
    delta = axiom_delta(baseline, result)
    axioms = baseline["lean"].get("axioms")
    endpoints = [
        result,
        explicit["after"],
        reverse["before"],
        reverse["after"],
        trip["before"],
        trip["after"],
    ]
    same_axioms = bool(axioms) and all(
        check is not None and check["lean"].get("axioms") == axioms for check in endpoints
    )
    return {
        "python": platform.python_version(),
        "timing": f"Median wall nanoseconds per source over {REPEATS} warm parse + analyze runs",
        "readability": "Source length, maximum line length and retained goals are proxies. No reader scores.",
        "steps": steps,
        "sources": len(texts),
        "localRates": {
            key: [sum(row[key] for row in rows), steps]
            for key in (
                "found",
                "sameGoalAndBranch",
                "exactReasonInCompleteHits",
                "firstCompleteHitExact",
                "isolatedEdits",
            )
        },
        "totals": {
            mode: {
                key: sum(row[mode][key] for row in rows)
                for key in (
                    "namedLemmaUses",
                    "localFactUses",
                    "reflexivityUses",
                    "autoUses",
                    "characters",
                    "reasonCharacters",
                )
            }
            for mode in ("explicit", "automatic")
        },
        "medianCaseNs": {
            mode: median(row[mode]["medianLocalNs"] for row in rows)
            for mode in ("explicit", "automatic")
        },
        "searchWork": sum(row["searchWork"] for row in rows),
        "cases": rows,
        "explicitLean": compact_lean(baseline),
        "automaticLean": compact_lean(result),
        "axiomDelta": delta,
        "axiomsPreserved": same_axioms,
        "statementPreserved": result["statementPreserved"],
        "roundtrip": summarize_trip(trip),
        "explicitRoundtrip": summarize_trip(explicit),
        "leanRoundtrip": {**summarize_trip(reverse), **imported_names(lean_source)},
        "negativeControls": negatives,
        "verified": (
            same_axioms
            and result["verified"]
            and all(t["verified"] for t in (explicit, reverse, trip))
            and all(c["passed"] for c in negatives["cases"].values())
        ),
    }


if __name__ == "__main__":
    report = run(sources())
    print(json.dumps(report, ensure_ascii=False, indent=2))
    raise SystemExit(0 if report["verified"] else 1)
