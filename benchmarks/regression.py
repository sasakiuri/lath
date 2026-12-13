"""Compare matched worker or syntax measurements under an explicit slowdown limit."""

import argparse
import json
import math
from pathlib import Path
from statistics import median


def _times(report: dict) -> dict:
    stages = report.get("stages") or {key: report[key] for key in ("python", "rust")}
    times = {}
    for key, stage in stages.items():
        values = stage["samplesNs"]
        if not values or any(type(x) is not int or x <= 0 for x in values):
            raise ValueError(f"invalid timing in {key}")
        if stage["medianNs"] != median(values):
            raise ValueError(f"inconsistent median in {key}")
        count = 1 if key in ("workerLaunch", "firstVerify") else report["repeats"]
        if len(values) != count or stage.get("count", count) != count:
            raise ValueError(f"inconsistent sample count in {key}")
        times[key] = stage["medianNs"]
    return times


def compare(baseline: dict, current: dict, max_ratio: float) -> dict:
    if not math.isfinite(max_ratio) or max_ratio < 1:
        raise ValueError("max-ratio must be finite and at least 1")
    for key in ("input", "repeats", "method", "mirVersion", "axioms", "search"):
        if baseline.get(key) != current.get(key):
            raise ValueError(f"mismatched {key}")
    for key in (
        "platform",
        "python",
        "lean",
        "lake",
        "mathlibManifestRev",
        "worker",
        "benchmarkSha256",
    ):
        if baseline["environment"].get(key) != current["environment"].get(key):
            raise ValueError(f"mismatched {key}")
    before, after = _times(baseline), _times(current)
    if before.keys() != after.keys():
        raise ValueError("mismatched stages")
    ratios = {key: after[key] / value for key, value in before.items()}
    return {
        "maxRatio": max_ratio,
        "ratios": ratios,
        "slower": [key for key, ratio in ratios.items() if ratio > max_ratio],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("current", type=Path)
    parser.add_argument("--max-ratio", type=float, required=True)
    args = parser.parse_args()
    try:
        report = compare(
            json.loads(args.baseline.read_bytes()),
            json.loads(args.current.read_bytes()),
            args.max_ratio,
        )
    except (KeyError, TypeError, ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))
    return int(bool(report["slower"]))


if __name__ == "__main__":
    raise SystemExit(main())
