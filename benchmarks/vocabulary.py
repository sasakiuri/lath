"""Measure author-facing proof vocabulary and exact local reconstruction."""

import json
from collections import Counter

from benchmarks.completion import EXAMPLE_NAMES, sources
from lath.check import analyze, materialize
from lath.model import Step
from lath.syntax import parse, render
from lath.verify import ROOT


def reason_kind(step: Step, context: dict, earlier: set[str]) -> str:
    """Distinguish syntax from local names using each step's branch scope."""
    if step.reason.startswith("?") or step.reason in {"sorry", "admit"}:
        return "unfinished"
    if step.backend:
        return "leanFallbacks"
    if step.needs_proof:
        # The AST normalizes both spellings and one-line conclusions to auto.
        if step.reason == "auto" and step.text.partition(" by ")[2].strip() == "auto":
            return "legacyAuto"
        return "natural"
    head = step.reason.split()[0]
    if head in context["assumptions"] or head in earlier:
        return "localNames"
    return "leanTerms"


def audit(pairs: list[tuple[str, str]]) -> dict:
    """Check each complete Lath document against a fixed explicit Lean document."""
    legacy = Counter(dict.fromkeys(("calc", "case lt", "case eq", "case succ"), 0))
    reasons = Counter(
        dict.fromkeys(
            ("leanTerms", "leanFallbacks", "localNames", "natural", "legacyAuto", "unfinished"), 0
        )
    )
    methods = Counter()
    matched = 0
    mismatches = []
    for text, code in pairs:
        doc = parse(text)
        expected = parse(code, lean=True)
        report = analyze(doc, text)
        # Only complete grammar productions can match after parsing. Inline
        # comments, variables and theorem names are never keyword occurrences.
        for line in text.splitlines():
            match line.partition("--")[0].split():
                case ["calc"]:
                    legacy["calc"] += 1
                case ["case", "lt" | "eq" as label, _]:
                    legacy[f"case {label}"] += 1
                case ["case", "succ", _, _]:
                    legacy["case succ"] += 1
        earlier = set()
        for theorem, info in zip(doc, report["declarations"], strict=True):
            for step, context in zip(theorem.steps, info["steps"], strict=True):
                reasons[reason_kind(step, context, earlier)] += 1
                if step.method is not None:
                    methods[step.method] += 1
            earlier.add(theorem.claim.name)
        if not report["diagnostics"] and not report["obligations"]:
            explicit = materialize(doc, report)
            if explicit == expected and parse(render(explicit, lean=True), lean=True) == expected:
                matched += 1
                continue
        mismatches.append([t.claim.name for t in doc])
    legacy["by auto"] = reasons["legacyAuto"]
    return {
        "steps": reasons.total(),
        "legacyAbbreviations": legacy,
        "reasons": reasons,
        "namedMethods": methods,
        "reconstructedDocuments": [matched, len(pairs)],
        "mismatches": mismatches,
    }


def run() -> dict:
    historical = [(text, render(parse(text), lean=True)) for text in sources()]
    reprinted = [(render(parse(code, lean=True)), code) for _, code in historical]
    current = []
    for name in EXAMPLE_NAMES:
        path = ROOT / "examples" / name
        current.append(
            (
                path.with_suffix(".lath").read_text(encoding="utf-8"),
                path.with_suffix(".lean").read_text(encoding="utf-8"),
            )
        )
    return {
        "method": [
            "Historical inputs are the completion corpus with five examples frozen at 8c54210.",
            "Natural reprints use the same explicit Lean targets. Current examples use paired Lean files.",
            "Each step has one reason category. Legacy auto is also a structural abbreviation.",
            "Named methods are a subset of natural reasons, which also include automatic reasoning and prose.",
            "Lean terms include rfl. Explicit Lean escapes are counted separately.",
            "Reconstruction compares complete materialized documents and reparsed Lean with the target.",
            "These are local structural measurements. They do not establish kernel acceptance or readability.",
        ],
        "historical": audit(historical),
        "reprinted": audit(reprinted),
        "current": audit(current),
    }


if __name__ == "__main__":
    result = run()
    print(json.dumps(result, indent=2, ensure_ascii=False))
    raise SystemExit(
        int(any(result[key]["mismatches"] for key in ("historical", "reprinted", "current")))
    )
