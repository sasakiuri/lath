"""Replay paired submissions through the same claim and axiom checks."""

import math
from pathlib import Path

from lath.check import materialize
from lath.model import ParseError
from lath.syntax import parse, render
from lath.verify import verify

HERE = Path(__file__).resolve().parent
TASKS = {"practice": ("strict_bound", "larger"), "heldOut": ("sandwich", "two_steps")}
LANGUAGES = ("lath", "lean")


def references() -> dict:
    """Load the questions from the checkout, never from the submission."""
    sources = {}
    for split, names in TASKS.items():
        base = HERE.parent / "examples" if split == "practice" else HERE
        for name in names:
            text = (base / f"{name}.lath").read_text(encoding="utf-8")
            sources[name] = {"lath": text, "lean": render(parse(text), lean=True)}
    return sources


def check_references(sources: dict) -> dict:
    revisions = {}
    for name, pair in sources.items():
        original = parse(pair["lath"])
        if (
            len(original) != 1
            or original[0].claim.name != name
            or parse(pair["lean"], lean=True) != materialize(original)
        ):
            raise ValueError(f"Reference mismatch for {name}")
        revisions[name] = {}
        for language in LANGUAGES:
            check = verify(pair[language], lean=language == "lean")
            if not check["verified"]:
                raise ValueError(f"Invalid {language} reference for {name}: {check}")
            revisions[name][language] = check["revision"]
    return revisions


def measure(value, *, tokens=False):
    if type(value) is int and value > 0:
        return value
    if not tokens and type(value) is float and math.isfinite(value) and value > 0:
        return value
    raise ValueError("Expected positive integer tokens and finite positive seconds")


def score(attempts: list, reference: str, lean: bool, config: dict) -> dict:
    """Charge each submitted draft, stopping on success or budget exhaustion."""
    if not isinstance(attempts, list):
        raise TypeError("Expected an ordered list of attempts")
    tokens, seconds = 0, 0
    trials = []
    passed = False
    for attempt in attempts:
        if not isinstance(attempt, dict) or not isinstance(attempt.get("source"), str):
            raise TypeError("Expected an attempt with source text")
        tokens += measure(attempt.get("tokens"), tokens=True)
        seconds += measure(attempt.get("seconds"))
        if tokens > config["tokenBudget"] or seconds > config["timeBudgetSeconds"]:
            trials.append({"status": "over_budget"})
            break
        try:
            report = verify(attempt["source"], against=reference, lean=lean)
        except ParseError as error:
            trials.append({"status": "syntax_error", "line": error.line})
            continue
        status = report["lean"]["status"]
        if status in ("unavailable", "audit_failed"):
            raise ValueError(f"Verification infrastructure failed: {report['lean']}")
        passed = report["verified"]
        trials.append(
            {
                "status": status,
                "verified": passed,
                "revision": report["revision"],
                "diagnostics": [d["code"] for d in report["diagnostics"]],
            }
        )
        if passed:
            break
    if len(trials) != len(attempts):
        raise ValueError("Unexpected drafts after success or budget exhaustion")
    return {
        "firstPass": passed and len(trials) == 1,
        "solved": passed,
        "tokens": tokens,
        "seconds": seconds,
        "checks": sum(t["status"] != "over_budget" for t in trials),
        "leanChecks": sum(t["status"] in ("accepted", "rejected") for t in trials),
        "attempts": trials,
    }


def summarize(tasks: dict) -> dict:
    first = sum(task["firstPass"] for task in tasks.values())
    solved = sum(task["solved"] for task in tasks.values())
    return {
        "firstPass": [first, len(tasks)],
        "repairs": [solved - first, len(tasks) - first],
        "solved": [solved, len(tasks)],
        **{
            key: sum(row[key] for row in tasks.values())
            for key in ("checks", "leanChecks", "tokens")
        },
        "tasks": tasks,
    }


def evaluate(run: dict) -> dict:
    if not isinstance(run, dict):
        raise TypeError("Expected one paired run")
    for key in ("model", "tokenizer"):
        if not isinstance(run.get(key), str) or not run[key].strip():
            raise ValueError(f"Missing {key}")
    measure(run.get("tokenBudget"), tokens=True)
    measure(run.get("timeBudgetSeconds"))
    answers = run.get("answers")
    if not isinstance(answers, dict) or set(answers) != set(LANGUAGES):
        raise ValueError("Both lath and lean answers are required")
    sources = references()
    for submitted in answers.values():
        if not isinstance(submitted, dict) or submitted.keys() - sources.keys():
            raise ValueError("Unknown tasks or invalid answer mapping")
    results = {key: run[key] for key in ("model", "tokenizer", "tokenBudget", "timeBudgetSeconds")}
    if "method" in run:
        results["method"] = run["method"]
    results["references"] = check_references(sources)
    for language in LANGUAGES:
        results[language] = {}
        for split, names in TASKS.items():
            tasks = {
                name: score(
                    answers[language].get(name, []),
                    sources[name][language],
                    language == "lean",
                    run,
                )
                for name in names
            }
            results[language][split] = summarize(tasks)
    return results
