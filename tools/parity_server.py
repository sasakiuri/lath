"""Check the server's advertised capabilities against the pinned protocol sources."""

import json
from pathlib import Path
import re
import subprocess
import tempfile

from tools.parity_lean import reconcile, unique


METHOD = re.compile(r'"((?:\$|[a-zA-Z]+)(?:/[\w-]+)+|initialize|initialized|shutdown|exit)"')
# Includes requests handled by the watchdog, outside the worker's registry.
PROVIDERS = {
    "workspaceSymbolProvider": "workspace/symbol",
    "typeDefinitionProvider": "textDocument/typeDefinition",
    "textDocumentSync": "textDocument/didOpen textDocument/didChange textDocument/didSave textDocument/didClose",
    "semanticTokensProvider": "textDocument/semanticTokens/range textDocument/semanticTokens/full",
    "renameProvider": "textDocument/prepareRename textDocument/rename",
    "referencesProvider": "textDocument/references",
    "inlayHintProvider": "textDocument/inlayHint",
    "hoverProvider": "textDocument/hover",
    "foldingRangeProvider": "textDocument/foldingRange",
    "documentSymbolProvider": "textDocument/documentSymbol",
    "documentHighlightProvider": "textDocument/documentHighlight",
    "definitionProvider": "textDocument/definition",
    "declarationProvider": "textDocument/declaration",
    "completionProvider": "textDocument/completion completionItem/resolve",
    "codeActionProvider": "textDocument/codeAction codeAction/resolve",
    "callHierarchyProvider": "textDocument/prepareCallHierarchy callHierarchy/incomingCalls callHierarchy/outgoingCalls",
}


def sites(lean):
    result = {}
    for folder in ("Server", "Data/Lsp"):
        for path in sorted((lean / folder).rglob("*.lean")):
            for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                if not line.lstrip().startswith(("--", "/-")):
                    for name in METHOD.findall(line):
                        result.setdefault(name, []).append([str(path.relative_to(lean)), number])
    return result


def packet(method, params, identifier=None):
    body = dict(jsonrpc="2.0", method=method, params=params)
    if identifier is not None:
        body.update(id=identifier)
    data = json.dumps(body).encode()
    return f"Content-Length: {len(data)}\r\n\r\n".encode() + data


def responses(raw):
    result = {}
    while raw:
        header = re.match(rb"Content-Length: ([0-9]+)\r\n\r\n", raw)
        if not header:
            raise ValueError("Missing LSP header")
        end = header.end() + int(header[1])
        if end > len(raw):
            raise ValueError("Truncated server packet")
        item = json.loads(raw[header.end():end])
        if item.get("jsonrpc") != "2.0" or "id" not in item or "error" in item:
            raise ValueError("Unexpected server response")
        unique(result, item["id"], item)
        raw = raw[end:]
    if result.keys() != {1, "register_lean_watcher", 2} or result[2].get("result", False) is not None:
        raise ValueError("Missing or extra response at initialization or shutdown")
    watcher = result["register_lean_watcher"]
    if (watcher["method"] != "client/registerCapability" or
            [r["method"] for r in watcher["params"]["registrations"]] != ["workspace/didChangeWatchedFiles"]):
        raise ValueError("Unexpected server watcher")
    return dict(result[1]["result"], watcher=watcher["params"])


def handshake(ctx):
    with tempfile.TemporaryDirectory(prefix="parity-server-") as tmp:
        request = packet("initialize", dict(processId=None, rootUri=Path(tmp).as_uri(),
                                             clientInfo=dict(name="LathInventory", version="1"),
                                             capabilities={}), 1)
        request += packet("initialized", {}) + packet("shutdown", None, 2) + packet("exit", None)
        proc = subprocess.run([ctx.prefix / "bin/lean", "--server"], cwd=tmp, env=ctx.env,
                              input=request, capture_output=True, timeout=60, check=True)
        if proc.stderr:
            raise ValueError(f"Unexpected server diagnostics {proc.stderr[:200]!r}")
        return responses(proc.stdout)


def check(server, locations, handlers):
    if server["serverInfo"] != {"name": "Lean 4 Server", "version": "0.3.0"}:
        raise ValueError("Changed Lean server")
    caps = server["capabilities"]
    reconcile("Server capabilities", dict.fromkeys(PROVIDERS), dict.fromkeys(caps))
    if not all(caps.values()) or not all((
        caps["semanticTokensProvider"]["full"], caps["semanticTokensProvider"]["range"],
        caps["textDocumentSync"]["openClose"], caps["textDocumentSync"]["change"] == 2,
        caps["textDocumentSync"]["save"], caps["renameProvider"]["prepareProvider"],
        caps["codeActionProvider"]["resolveProvider"], caps["completionProvider"]["resolveProvider"],
    )):
        raise ValueError("Absent server feature")
    required = {n for group in PROVIDERS.values() for n in group.split()}
    required.update(n for n, (kind, _, _) in handlers.items() if kind != "rpc")
    required.update(("initialize", "initialized", "shutdown", "exit",
                     "client/registerCapability", "workspace/didChangeWatchedFiles"))
    if not required <= locations.keys():
        raise ValueError(f"Missing protocol method {sorted(required - locations.keys())}")
