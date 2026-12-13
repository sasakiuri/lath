"""Stage timings for the Python reference and its fresh-process Lean backend."""

import argparse
import hashlib
import json
import platform
import subprocess
import sys
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from lath.check import analyze
from lath.editor import replace_step
from lath.inference import search
from lath.rules import DEFAULT_BUDGET, candidates
from lath.syntax import IMPORT, parse, render
from lath.verify import ROOT, verify

EXAMPLE = "examples/strict_bound"
LEAN = ["lake", "env", "lean", "-DautoImplicit=false", "--stdin"]


def command(args: list[str], source: str = "") -> str:
    result = subprocess.run(
        args, cwd=ROOT, input=source, text=True, capture_output=True, check=True, timeout=90
    )
    return result.stdout


def peak_rss() -> dict | None:
    """Process lifetime high-water marks, not stage costs or summed memory."""
    if sys.platform not in ("linux", "darwin"):
        return None
    import resource

    scale = 1024 if sys.platform == "linux" else 1
    return {
        "pythonBytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * scale,
        "largestChildBytes": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * scale,
    }


def environment() -> dict:
    packages = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    digest = hashlib.sha256()
    for path in sorted((ROOT / "lath").glob("*.py")):
        digest.update(path.name.encode())
        digest.update(path.read_bytes())
    return {
        "python": sys.version,
        "platform": platform.platform(),
        "machine": platform.machine(),
        "pythonSourceSha256": digest.hexdigest(),
        "benchmarkSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "leanToolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlibManifestRev": next(p["rev"] for p in packages if p["name"] == "mathlib"),
    }


def benchmark(repeats: int = 3, *, local_only: bool = False) -> dict:
    if repeats < 1:
        raise ValueError("repeats must be positive")
    source = (ROOT / f"{EXAMPLE}.lath").read_text(encoding="utf-8")
    lean = (ROOT / f"{EXAMPLE}.lean").read_text(encoding="utf-8")
    doc = parse(source)
    imported = parse(lean, lean=True)
    claim = doc[0].claim
    context = (list(claim.variables), dict(claim.assumptions), {})
    stages = {}
    report = {
        "environment": environment(),
        "input": {
            "path": EXAMPLE,
            "lathSha256": hashlib.sha256(source.encode()).hexdigest(),
            "leanSha256": hashlib.sha256(lean.encode()).hexdigest(),
            "searchGoal": str(claim.goal),
            "searchBudget": DEFAULT_BUDGET,
        },
        "repeats": repeats,
        "localOnly": local_only,
        "stages": stages,
        "method": [
            "One untimed warmup per in-process stage. Samples are wall time per call.",
            "Parsing builds the AST. There is no separate Python IR or type inference pass.",
            "Search includes candidate matching and term construction. Stage times overlap.",
            "Conversion includes parsing and rendering. Render-only inputs are pre-parsed.",
        ],
    }

    def measure(name, operation, *, warm=True, expected=None):
        if warm:
            operation()
        samples = []
        for _ in range(repeats):
            start = perf_counter_ns()
            result = operation()
            samples.append(perf_counter_ns() - start)
            if expected is not None and result != expected:
                raise RuntimeError(f"Unexpected output in {name}")
        stages[name] = {"samplesNs": samples, "medianNs": median(samples)}
        return result

    measure("parseLathAst", lambda: parse(source))
    measure("parseLeanAst", lambda: parse(lean, lean=True))
    checks = measure("localAnalysis", lambda: analyze(doc, source))
    if checks["diagnostics"] or checks["obligations"]:
        raise RuntimeError("Invalid reference input")
    hits = measure("candidates", lambda: candidates(claim.goal, *context))
    proof = measure("searchWithTerm", lambda: search(claim.goal, claim.domain, *context))
    if proof["status"] != "found" or not any(
        h["reference"] == proof["term"] and not h["remaining"] for h in hits
    ):
        raise RuntimeError("Failed to recover the expected direct proof")
    report["localProofTerm"] = proof["term"]
    measure("renderLean", lambda: render(doc, lean=True), expected=lean)
    measure("renderLath", lambda: render(imported), expected=source)
    measure("lathToLean", lambda: render(parse(source), lean=True), expected=lean)
    measure("leanToLath", lambda: render(parse(lean, lean=True)), expected=source)

    if not local_only:
        report["method"] += [
            "External samples use fresh processes with no warmup. OS caches are not cleared.",
            "Lean version includes toolchain launch. The stdin controls both include Lake.",
            "Mathlib overhead is a difference of medians, not an isolated loader trace.",
            "Verification includes elaboration, kernel checking and axiom audit.",
            "Edits alternate s1 between auto and hab, then fully reverify against the original.",
            "RSS is the lifetime peak for Python and the largest child, not a stage delta.",
        ]
        cli = [sys.executable, "-m", "lath", "to-lean", EXAMPLE + ".lath"]
        measure("cliToLean", lambda: command(cli), warm=False, expected=lean)
        version = measure("leanVersion", lambda: command(["lean", "--version"]), warm=False)
        report["environment"].update(
            lean=version.strip(), lake=command(["lake", "--version"]).strip()
        )
        measure("lakeLeanEmpty", lambda: command(LEAN), warm=False)
        measure("lakeLeanMathlib", lambda: command(LEAN, IMPORT + "\n"), warm=False)
        report["mathlibImport"] = IMPORT
        report["estimatedImportOverheadNs"] = (
            stages["lakeLeanMathlib"]["medianNs"] - stages["lakeLeanEmpty"]["medianNs"]
        )

        def checked(text, *, against=None):
            result = verify(text, against=against)
            if not result["verified"]:
                raise RuntimeError(f"Verification failed: {result['lean']}")
            return result["lean"]["axioms"]

        axioms = measure("verify", lambda: checked(source), warm=False)
        current = source

        def edit_and_verify():
            nonlocal current
            reason = "auto" if current == source else "hab"
            current = replace_step(current, claim.name, "s1", f"a ≤ b  by {reason}")
            return checked(current, against=source)

        measure("editAndReverify", edit_and_verify, warm=False, expected=axioms)
        report["axioms"] = axioms
    report["peakRss"] = peak_rss()
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--local-only", action="store_true", help="skip CLI, Lean and verification")
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    print(json.dumps(benchmark(args.repeats, local_only=args.local_only), indent=2))


if __name__ == "__main__":
    main()
