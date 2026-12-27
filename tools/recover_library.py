"""Recover editable Lath library modules from an observed, qualified project.

This development command reads the *original* inspector stream and writes
source to a new directory. Neither compiler nor candidate calls it.
"""

import argparse
import json
from pathlib import Path

from tools.formal_declarations import inventories
from tools.formal_import import manuscript
from tools.formal_projects import ANTHROPIC, OPENAI, digest, module_file, require


ROOT = Path(__file__).resolve().parents[1]


def notice(project, module, supplied):
    path = module_file(module)
    if project == ANTHROPIC:
        lines = [f"Adapted from Anthropic's isp-hilbert-spaces/{path}.",
                 "Copyright 2026 Anthropic, PBC. Apache-2.0. See the project NOTICE."]
    else:
        lines = [f"Adapted from OpenAI's lean/{path}.",
                 "Apache-2.0. See the notices in formal-math.md."]
    lines.append(f"Recovered from the checked declarations at {project.revision}.")
    for name in sorted(supplied):
        lines.append(f"The project supplies {name} from a separate manuscript.")
    return "".join("-- " + line + "\n" for line in lines)


def recover(project, stream, modules, supplied, directory):
    require(modules and len(set(modules)) == len(modules) and set(modules) <= set(project.library),
            "Choose distinct supporting modules from one project")
    require(len(set(supplied)) == len(supplied), "Repeated proof")
    evidence = ROOT / "docs/evidence"
    original = (evidence / (project.task + "-reference.json")).read_bytes()
    inventory = json.loads((evidence / (project.task + "-library.json")).read_text())
    require(inventory["upstream"] == project.revision and inventory["referenceSHA256"] == digest(original),
            "Wrong source inventory")
    data = stream.read_bytes()
    require(digest(data) == inventory["observations"]["LathDeclarations.jsonl"],
            "The observed original declarations have changed")
    given = {m: [] for m in modules}
    for name in supplied:
        theorem = inventory["declarations"].get(name)
        require(theorem and theorem["module"] in given and theorem["kind"] == "theorem",
                "Unknown separately supplied proof")
        given[theorem["module"]].append(name)

    drafts = {}
    for group in inventories(data.splitlines(), project.modules):
        if group.module in given:
            items = given[group.module]
            drafts[group.module] = (notice(project, group.module, items)
                                    + manuscript(group, supplied=items))
    require(set(drafts) == set(modules), "Missing source")
    directory.mkdir()
    for module, text in drafts.items():
        output = directory / (module.split(".")[-1] + ".lath")
        with output.open("x", encoding="utf-8", newline="") as f:
            f.write(text)
        print(digest(text.encode()), output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=["RP02", "OA02"])
    parser.add_argument("stream", type=Path, help="Original LathDeclarations.jsonl")
    parser.add_argument("directory", type=Path, help="New directory for the manuscript drafts")
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--supplied", action="append", default=[], help="Theorem supplied separately")
    args = parser.parse_args()
    recover(ANTHROPIC if args.project == "RP02" else OPENAI, args.stream, args.modules,
            args.supplied, args.directory)
