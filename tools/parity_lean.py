"""Reconcile the public Lean inventory. This does not grant proof credit."""

from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re


def digest(rows):
    return hashlib.sha256(json.dumps(
        rows, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    ).encode()).hexdigest()


def unique(table, key, value):
    if key in table:
        raise ValueError(f"Duplicate inventory entry {key!r}")
    table[key] = value


def reconcile(what, expected, actual):
    if expected != actual:
        missing = sorted(expected.keys() - actual.keys())[:2]
        extra = sorted(actual.keys() - expected.keys())[:2]
        changed = next((k for k in expected if k in actual and expected[k] != actual[k]), None)
        raise ValueError(f"{what} mismatch, missing {missing}, extra {extra}, changed {changed!r}")


def kernel_sources(lean):
    """Read the four inductive headers directly from this Lean installation."""
    result = {}
    for name in ("Declaration", "ConstantInfo", "Expr", "Level"):
        path = lean / (("Declaration" if name == "ConstantInfo" else name) + ".lean")
        text = path.read_text()
        start = text.index(f"inductive {name} where\n")
        fragment = re.split(r"(?m)^with$|^  deriving ", text[start:], maxsplit=1)[0]
        for ctor in re.finditer(r"(?m)^  \| (\w+)\b", fragment):
            line = text.count("\n", 0, start + ctor.start()) + 1
            unique(result, f"Lean.{name}.{ctor[1]}", (f"Lean.{name}", path.name, line))
    return result


# On this pin, built-in LSP registrations use a string literal. Procedure
# registrations quote a fully qualified name or use the enclosing namespace.
HANDLER = re.compile(
    r"(?m)^ *(?:builtin_initialize +)?(?:Server\.)?register"
    r"(BuiltinRpcProcedure|LspRequestHandler|(?:Partial|Complete)StatefulLspRequestHandler)"
    r'\s+("[^"\n]+"|`{1,2}[.\w]+)'
)


def server_sources(lean):
    result = {}
    for path in sorted(lean.rglob("*.lean")):
        text = path.read_text()
        for match in HANDLER.finditer(text):
            token = match[2]
            if match[1] == "BuiltinRpcProcedure":
                kind = "rpc"
                method = token.lstrip("`")
                if token.startswith("``"):
                    namespace = re.findall(r"(?m)^namespace ([\w.]+)$", text[:match.start()])[-1]
                    method = namespace + "." + method
            else:
                kind = "stateful" if "Stateful" in match[1] else "request"
                method = json.loads(token)
            line = text.count("\n", 0, match.start()) + 1
            unique(result, method, (kind, str(path.relative_to(lean)), line))
    return result


@dataclass
class Inventory:
    constructors: dict
    methods: dict
    parsers: dict
    modules: dict
    artifacts: dict
    shared: list
    examples: dict


def observations(lines, lean: Path, examples=()):
    """Match the two streams by identity, never by their aggregate sizes."""
    constructors = kernel_sources(lean)
    methods = server_sources(lean)
    signatures = {k.split(".")[-1] for k, v in constructors.items() if v[0] == "Lean.ConstantInfo"}
    kinds, handlers, tables, registrations = {}, {}, {}, {}
    modules, artifacts, constants, shared, selected = {}, {}, {}, {}, {}
    declarations = defaultdict(list)
    ended = False
    for index, line in enumerate(lines, 1):
        row = json.loads(line)
        if ended or not isinstance(row, list) or not all(isinstance(s, str) for s in row):
            raise ValueError(f"Malformed or trailing inventory row {index}")
        match row:
            case ["constructor", family, name]:
                unique(kinds, name, family)
            case [("rpc" | "request" | "stateful") as kind, name]:
                unique(handlers, name, kind)
            case ["builtin", category, name, origin]:
                unique(registrations, (category, name, ""), (origin, "builtin"))
            case ["registered", category, name, origin, scope, module]:
                unique(registrations, (category, name, scope), (origin, module))
            case ["active", category, name, origin]:
                unique(tables, (category, name, ""), origin)
            case ["scoped", category, name, origin, scope] if scope:
                unique(tables, (category, name, scope), origin)
            case ["module", module, size, path, *imports] if module and size.isdecimal():
                if not path.endswith(".olean"):
                    raise ValueError(f"Missing compiled artifact for {module}")
                unique(artifacts, module, Path(path))
                unique(modules, module, {"imports": imports, "stored": int(size)})
            case ["stored", module, name, kind] if name and kind in signatures:
                if module not in modules:
                    raise ValueError(f"Unknown module {module}")
                unique(constants, name, (module, kind))
            case ["shared", module, name, first]:
                if (first == module or module not in modules or
                        constants.get(name) != (first, "thmInfo")):
                    raise ValueError(f"Invalid shared theorem {name}")
                unique(shared, (module, name), first)
            case ["loaded", module, name, kind]:
                if constants.pop(name, None) != (module, kind):
                    raise ValueError(f"Unmatched live declaration {name} in {module}")
                declarations[module].append((name, kind))
                if name in examples:
                    unique(selected, name, (module, kind))
            case ["end"]:
                ended = True
            case _:
                raise ValueError(f"Unexpected inventory row {index} {row!r}")

    if not ended or not modules or not declarations or not registrations or constants:
        raise ValueError(f"Incomplete inventory, unmatched declaration {next(iter(constants), None)}")
    reconcile("Kernel", {k: v[0] for k, v in constructors.items()}, kinds)
    reconcile("Server", {k: v[0] for k, v in methods.items()}, handlers)
    reconcile("Parsers", {k: v[0] for k, v in registrations.items()}, tables)
    for key, (origin, module) in registrations.items():
        if origin not in modules or (module != "builtin" and module not in modules):
            raise ValueError(f"Unknown parser origin {key!r}")
    reconcile("Public examples", dict(examples), selected)
    repeated = Counter(m for m, _ in shared)
    for name, entry in modules.items():
        if any(m not in modules for m in entry["imports"]):
            raise ValueError(f"Unresolved import of {name}")
        rows = declarations[name]
        if len(rows) + repeated[name] != entry["stored"]:
            raise ValueError(f"Wrong stored declaration count for {name}")
        entry.update(kinds=dict(Counter(k for _, k in rows)), declarations=digest(sorted(rows)))
    return Inventory(constructors, methods, registrations, modules, artifacts,
                     sorted([*key, first] for key, first in shared.items()), selected)
