"""Pin the public VS Code client and compare its manifest with its handlers."""

import hashlib
import json
import re
import subprocess

from tools.parity_lean import digest, reconcile, unique


REVISION = "5a938adc7913fbb4e177391bc2b762a35ab29153"
VERSION = "0.0.205"
PACKAGE = "23403f387fcb39123689a34ebe77b8cc4347a6ed213c2eefbfb81e5283a98edb"
REGISTER = re.compile(r"\.register(Command|TextEditorCommand|LeanEditorCommand)\(\s*([^,\n]+)")


def git(root, *args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "-C", root, *args], text=True, timeout=30
    ).strip()


def commands(package, sources):
    declared = {}
    handlers = {}
    wrappers = []
    for item in package["contributes"]["commands"]:
        unique(declared, item["command"], item["title"])
    for path, text in sources.items():
        for handler in REGISTER.finditer(text):
            token = handler[2]
            line = text.count("\n", 0, handler.start()) + 1
            if handler[1] == "TextEditorCommand" and token == "command":
                # The generic adapter is the body of registerLeanEditorCommand.
                # Its four named call sites, not the parameter, are actions.
                wrappers.append(path)
                continue
            if not re.fullmatch(r"'lean4[.\w]+'", token):
                raise ValueError(f"Unknown command registration {path}:{line}")
            unique(handlers, token[1:-1], {"path": path, "line": line, "handler": handler[1]})
    if wrappers != ["src/utils/leanEditorProvider.ts"]:
        raise ValueError("Unexpected editor command forwarding path")
    reconcile("Editor", dict.fromkeys(declared), dict.fromkeys(handlers))
    for binding in package["contributes"]["keybindings"]:
        if binding["command"] not in handlers:
            raise ValueError(f"Unregistered shortcut {binding['command']}")
    return {key: dict(handlers[key], title=title) for key, title in sorted(declared.items())}


def placements(package, actions):
    """Each command has one palette entry. Other menus can refer to it repeatedly."""
    tables = package["contributes"]["menus"]
    submenus, palette = {}, {}
    for item in package["contributes"]["submenus"]:
        unique(submenus, item["id"], item)
    result = {n: [] for n in actions}
    opened = set()
    for name, items in tables.items():
        for pos, item in enumerate(items):
            if "submenu" in item:
                group = item["submenu"]
                if group not in submenus or "command" in item:
                    raise ValueError(f"Invalid submenu in {name}")
                opened.add(group)
            else:
                key = item["command"]
                if key not in actions:
                    raise ValueError(f"Unknown action {key}")
                if name == "commandPalette":
                    unique(palette, key, None)
                result[key].append([name, pos])
    reconcile("Palette", dict.fromkeys(actions), palette)
    if opened != submenus.keys() or not opened <= tables.keys():
        raise ValueError("Missing submenu")
    return result


def inventory(root):
    if git(root, "rev-parse", "HEAD") != REVISION:
        raise ValueError("Unexpected Lean client revision")
    if git(root, "status", "--porcelain", "--untracked-files=all", "--", "vscode-lean4"):
        raise ValueError("Modified Lean client")
    base = root / "vscode-lean4"
    raw = (base / "package.json").read_bytes()
    package = json.loads(raw)
    if package["version"] != VERSION or hashlib.sha256(raw).hexdigest() != PACKAGE:
        raise ValueError("Modified Lean client contributions")
    files = git(base, "ls-files", "--", "src/*.ts").splitlines()
    actual = sorted(p.relative_to(base).as_posix() for p in (base / "src").rglob("*.ts"))
    if files != actual or not files:
        raise ValueError("Untracked or missing Lean client source")
    sources = {name: (base / name).read_text(encoding="utf-8") for name in files}
    actions = commands(package, sources)
    menus = placements(package, actions)
    for name, data in actions.items():
        data["menus"] = menus[name]
        data["shortcuts"] = [row for row in package["contributes"]["keybindings"]
                             if row["command"] == name]
    return {
        "url": "https://github.com/leanprover/vscode-lean4",
        "revision": REVISION,
        "tree": git(root, "rev-parse", "HEAD^{tree}"),
        "version": VERSION,
        "engine": package["engines"]["vscode"],
        "package": PACKAGE,
        "implementation": digest(sources),
        "commands": actions,
    }
