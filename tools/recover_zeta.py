"""Recover the library behind the 17 zeta23 results from original checked terms.

Run with python3 -m tools.recover_zeta. The observer stream is independent
of the generated library. No text from a proof body in a Lean file is read
as a Lath term. The source files supply the upstream notices.
"""

import argparse
import gzip
from pathlib import Path
import re

from tools.formal_declarations import Inventory, inventories
from tools.formal_import import manuscript
from tools.formal_projects import ANTHROPIC, digest, environment, module_file, require
from tools.formal_zeta import COMPLETE, fingerprint, headers, project, select


TACTIC = "Zeta23.FromPNTPlus.Tactic.AdditiveCombination"
TACTIC_IMPORTS = ["Init", "Init", "Mathlib.Tactic.Abel", "Mathlib.Tactic.LinearCombinationPrime"]
# Hash the typed declarations by physical module, including all copies.
# The independently checked entry solution and interface are in the
# observation but are deliberately outside this library conversion.
RECORDS = "f424e20aaf3cf785e342a8f5e68c9521887dd65e0d690cdf2b2b58ddc0ec1204"


def relative(module):
    return Path(module_file(module)).with_suffix(".lath")


def notice(module, data):
    header = re.split(r"^(?:module$|(?:public )?import )", data.decode(), 1, flags=re.M)[0].strip()
    require(header.startswith("/-") and header.endswith("-/") and "Copyright" in header,
            f"Missing upstream notice for {module}")
    lines = [f"Adapted from Anthropic's zeta23/{module_file(module)}."]
    if module == TACTIC:
        lines.append("Only the imports are needed by the checked proof terms.")
    else:
        lines.append(f"Recovered from checked declarations at {ANTHROPIC.revision}.")
    lines.extend(["Upstream notices follow.", *header.splitlines()])
    return "\n".join(("-- " + line).rstrip() for line in lines) + "\n"


def recover(selected, files, stream, directory):
    modules = [name for name in selected.modules if name != TACTIC]
    require(len(modules) == 189 and len(selected.library) == 188 and TACTIC in selected.library,
            "Wrong zeta23 module selection")
    records, imports, drafts = {}, {}, {}
    for group in inventories(stream, modules):
        name = group.module
        records[name] = group.inspect()
        imports[name] = group.imports
        if name in selected.library:
            drafts[name] = manuscript(group)
    # This source defines elaboration tools. The proof audit separately
    # requires every omitted declaration to be absent from the whole graph.
    imports[TACTIC] = TACTIC_IMPORTS
    drafts[TACTIC] = manuscript(Inventory(TACTIC, TACTIC_IMPORTS, [], []))
    require(fingerprint(imports) == COMPLETE, "Changed zeta23 imports")
    require(fingerprint(records) == RECORDS, "Changed zeta23 declaration")
    require(drafts.keys() == set(selected.library), "Missing zeta23 manuscript")
    directory.mkdir()
    for name in selected.library:
        out = directory / relative(name)
        out.parent.mkdir(parents=True, exist_ok=True)
        data = (notice(name, files[module_file(name)]) + drafts[name]).encode()
        with out.open("xb") as dest:
            dest.write(data)
        print(digest(data), out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="Provisioned formal math root")
    parser.add_argument("stream", type=Path, help="Original compressed LathDeclarations.jsonl.gz")
    parser.add_argument("directory", type=Path, help="New output directory")
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    upstream = project(root)
    files = upstream.inputs(root)
    graph = headers(root, upstream, files, environment(root, upstream))
    selected = select(upstream, graph, complete=True)
    with gzip.open(args.stream, "rt", encoding="utf-8") as stream:
        recover(selected, files, stream, args.directory)


if __name__ == "__main__":
    main()
