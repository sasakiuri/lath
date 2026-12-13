"""Measure the Python and release Rust arithmetic parsers on identical UTF-8 terms."""

import argparse
import hashlib
import json
import platform
import random
import subprocess
import sys
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from lath.mir import syntax_expr
from lath.syntax import parse
from lath.terms import expr

ROOT = Path(__file__).resolve().parents[1]
BINARY = (
    ROOT
    / "target"
    / "release"
    / ("lath-preview.exe" if sys.platform == "win32" else "lath-preview")
)
SEED = 20261213
GENERATED = 1024


def example_terms():
    """Yield canonical terms in definitions, hypotheses, goals, witnesses and steps."""
    for path in sorted((ROOT / "examples").rglob("*")):
        if path.suffix not in {".lath", ".lean"}:
            continue
        doc = parse(path.read_bytes().decode(), lean=path.suffix == ".lean")
        for definition in doc.definitions:
            yield definition.body
        for theorem in doc:
            for _, fact in theorem.claim.assumptions:
                yield fact.left
                yield fact.right
            yield theorem.claim.goal.left
            yield theorem.claim.goal.right
            for action in theorem.actions:
                if action.kind == "choose":
                    yield action.term
            for step in theorem.steps:
                if step.premise:
                    yield step.premise.left
                    yield step.premise.right
                yield step.goal.left
                yield step.goal.right


def generated_terms(count: int = GENERATED):
    """Generate bounded syntax, independently of typing and proof search."""
    rng = random.Random(SEED)

    def term(depth: int) -> str:
        if depth == 0 or rng.randrange(5) == 0:
            return rng.choice(("x", "y", "a_1", "Z", "0", "001", "42"))
        left = term(depth - 1)
        operator = rng.choice(("+", "*", "×", "·", "call", "^", "+"))
        if operator == "call":
            return f"bump ({left})"
        if operator == "^":
            return f"({left})^2"
        return f"({left}){operator}({term(depth - 1)})"

    for _ in range(count):
        value = term(rng.randint(1, 5))
        if rng.randrange(6) == 0:
            value = f"(↑({value} : ℕ) : ℝ)"
        yield value


def rust(command: str, data: bytes) -> dict:
    if not BINARY.is_file():
        raise FileNotFoundError("Build the Rust preview with cargo build --release --locked")
    run = subprocess.run(
        [BINARY, command], cwd=ROOT, input=data, capture_output=True, timeout=30, check=True
    )
    return json.loads(run.stdout)


def _sample(terms: list[str], encoded: bytes) -> tuple[int, int]:
    start = perf_counter_ns()
    parsed = [expr(text) for text in terms]
    python_ns = perf_counter_ns() - start

    response = rust("batch", encoded)
    rust_ns = response["parseNs"]
    if type(rust_ns) is not int or rust_ns < 0:
        raise ValueError("Invalid Rust parser duration")
    for text, node, result in zip(terms, parsed, response["results"], strict=True):
        if result != {"expr": syntax_expr(node), "text": str(node)}:
            raise ValueError(f"Parser disagreement for {text!r}")
    return python_ns, rust_ns


def benchmark(repeats: int = 7) -> dict:
    if repeats < 1:
        raise ValueError("repeats must be positive")
    examples = list(example_terms())
    terms = [*examples, *generated_terms()]
    encoded = json.dumps(terms, ensure_ascii=False, separators=(",", ":")).encode()
    _sample(terms, encoded)
    samples = [_sample(terms, encoded) for _ in range(repeats)]

    def summary(index):
        values = [measurement[index] for measurement in samples]
        return {"samplesNs": values, "medianNs": median(values)}

    return {
        "environment": {
            "platform": platform.platform(),
            "python": sys.version,
            "benchmarkSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "cargoLockSha256": hashlib.sha256((ROOT / "Cargo.lock").read_bytes()).hexdigest(),
            "binarySha256": hashlib.sha256(BINARY.read_bytes()).hexdigest(),
            "pythonParserSha256": hashlib.sha256((ROOT / "lath/terms.py").read_bytes()).hexdigest(),
        },
        "input": {
            "seed": SEED,
            "generated": GENERATED,
            "exampleOccurrences": len(examples),
            "terms": len(terms),
            "batchSha256": hashlib.sha256(encoded).hexdigest(),
        },
        "method": [
            "Parse one identical ordered batch of arithmetic expressions into owned trees.",
            "Discard one initial batch. Python reuses its interpreter. Each Rust batch runs in a fresh process.",
            "Durations exclude process launch, JSON transport, result projection, comparison and tree disposal.",
            "Every sample must agree on every syntax tree and canonical term. No proof checking is timed.",
        ],
        "repeats": repeats,
        "python": summary(0),
        "rust": summary(1),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=7)
    print(json.dumps(benchmark(parser.parse_args().repeats), indent=2))
