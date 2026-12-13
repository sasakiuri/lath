"""Command line interface. All checks and editor operations emit UTF-8 JSON."""

import argparse
import json
import sys
from pathlib import Path

from .backend import LeanWorker
from .check import revision, statement
from .editor import Conflict, edit, inspect_step
from .mir import export
from .model import ParseError
from .rules import DEFAULT_BUDGET, Budget
from .syntax import parse, render
from .verify import axiom_delta, roundtrip, verify


def arguments():
    parser = argparse.ArgumentParser(prog="python3 -m lath")
    commands = parser.add_subparsers(dest="command", required=True)
    serve = commands.add_parser("serve", help="handle local JSON Lines requests on standard input")
    serve.add_argument("--timeout", type=float, default=90, help="seconds per worker exchange")
    for command, description in {
        "ir": "export the versioned mathematical IR without certifying it",
        "format": "print a Lath manuscript with mathematical wording",
        "to-lean": "convert Lath to Lean without verifying",
        "from-lean": "convert the supported Lean subset to Lath without verifying",
        "verify": "check declarations and audit their Lean axioms",
        "roundtrip": "convert twice and verify both endpoints",
        "inspect": "show a calculation step's goal and context",
        "search": "list matching lemmas, inferred arguments and remaining premises",
        "try": "verify a replacement without writing",
        "apply": "write one verified replacement at a specific revision",
    }.items():
        sub = commands.add_parser(command, help=description)
        sub.add_argument("file", type=Path)
        sub.add_argument(
            "--budget",
            type=int,
            default=DEFAULT_BUDGET,
            help="work units per automatic proof (0..4096, default %(default)s)",
        )
        if command == "from-lean":
            sub.add_argument("--explicit", action="store_true", help="keep all Lean proof terms")
        if command in ("verify", "roundtrip", "try", "apply"):
            sub.add_argument(
                "--backend",
                choices=["reference", "worker"],
                default="reference",
                help="use the one-shot reference or the structured Lean worker",
            )
        if command == "verify":
            sub.add_argument(
                "--lean-search",
                action="append",
                default=[],
                metavar="NAME",
                help="request additional Lean Meta search (requires --backend worker)",
            )
            sub.add_argument("--against", type=Path, help="original .lath or .lean manuscript")
            sub.add_argument(
                "--expand", metavar="NAME", help="show the elaborated Lean declaration"
            )
        if command in ("inspect", "search", "try", "apply"):
            sub.add_argument("declaration")
            sub.add_argument("step", help="s1, s2, ... or ?holeName or line:8")
        if command in ("try", "apply"):
            sub.add_argument("replacement", help="one complete calculation step")
            sub.add_argument("--revision", required=command == "apply")
            sub.add_argument(
                "--draft",
                action="store_true",
                help="check an isolated repair while other holes remain",
            )
    return parser.parse_args()


def main() -> int:
    args = arguments()
    cmd = args.command
    source = ""
    backend = LeanWorker() if getattr(args, "backend", None) == "worker" else None
    try:
        if cmd == "serve":
            from .server import serve

            return serve(sys.stdin, sys.stdout, timeout=args.timeout)
        if cmd == "verify" and args.lean_search and backend is None:
            raise ValueError("--lean-search requires --backend worker")
        budget = Budget(args.budget).limit
        source = args.file.read_bytes().decode()
        lean = args.file.suffix == ".lean"
        if cmd == "ir":
            result = export(parse(source, lean=lean), source, budget=budget)
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return 0
        if cmd in ("to-lean", "from-lean", "format"):
            doc = parse(source, lean=cmd == "from-lean")
            print(
                render(
                    doc,
                    lean=cmd == "to-lean",
                    budget=budget,
                    explicit=cmd == "from-lean" and args.explicit,
                ),
                end="",
            )
            return 0
        if cmd == "verify":
            baseline = args.against.read_bytes().decode() if args.against else None
            baseline_lean = args.against.suffix == ".lean" if args.against else lean
            report = verify(
                source,
                against=baseline,
                lean=lean,
                baseline_lean=baseline_lean,
                expand=args.expand,
                backend=backend,
                search=tuple(args.lean_search),
                budget=budget,
            )
            if baseline is not None:
                report["axiomDelta"] = axiom_delta(
                    verify(baseline, lean=baseline_lean, budget=budget, backend=backend), report
                )
        elif cmd == "roundtrip":
            report = roundtrip(source, lean=lean, budget=budget, backend=backend)
        elif cmd in ("inspect", "search"):
            report = inspect_step(
                source, args.declaration, args.step, search=cmd == "search", budget=budget
            )
        else:
            report = edit(
                args.file,
                args.declaration,
                args.step,
                args.replacement,
                expected=args.revision,
                apply=cmd == "apply",
                draft=args.draft,
                backend=backend,
                budget=budget,
            )
    except (OSError, ValueError) as error:
        info = {
            "code": "edit.conflict" if isinstance(error, Conflict) else "input.error",
            "message": str(error),
            "revision": revision(source),
        }
        if isinstance(error, ParseError):
            if error.parsed_claim:
                info["parsedClaim"] = {
                    "declaration": error.parsed_claim.name,
                    "statement": statement(error.parsed_claim),
                    "checked": False,
                }
            info.update(
                code="syntax.unsupported",
                source={"line": error.line, "text": error.text},
                expected=error.expected,
                actual=error.text,
            )
        print(json.dumps(info, ensure_ascii=False), file=sys.stderr)
        return 2
    finally:
        if backend is not None:
            backend.close()
    print(json.dumps(report, ensure_ascii=False, indent=2))
    if cmd in ("try", "apply") and args.draft and report.get("stepAudit"):
        return 0 if report["stepAudit"]["verified"] else 1
    return 1 if report.get("verified") is False else 0


if __name__ == "__main__":
    sys.exit(main())
