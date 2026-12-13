"""Replay one JSON evidence file or validate just the fixed tasks."""

import argparse
import json
from pathlib import Path

from . import LANGUAGES, TASKS, check_references, evaluate, references


def main():
    parser = argparse.ArgumentParser(prog="python3 -m benchmarks")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-references", action="store_true")
    mode.add_argument("run", nargs="?", type=Path)
    args = parser.parse_args()
    try:
        if args.check_references:
            result = check_references(references())
        else:
            result = evaluate(json.loads(args.run.read_text(encoding="utf-8")))
    except (OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, ensure_ascii=False))
    if not args.check_references:
        for lang in LANGUAGES:
            for split in TASKS:
                successes, total = result[lang][split]["solved"]
                if successes < total:
                    return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
