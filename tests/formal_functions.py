"""Audit small closed library manuscripts on the public Lean 4.19 pin."""

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from tests.formal_audit import encode
from tests.formal_proofs import lean_env, summarize
from tests.formal_reference import INSPECT, ROOT, name_array
from tests.formal_scalars import PREVIEW, command
from tools.formal_projects import digest, require


def mathlib_environment():
    packages = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    revisions = {item["name"]: item["rev"] for item in packages}
    require(len(revisions) == len(packages) and
            revisions.get("mathlib") == "c44e0c8ee63ca166450922a373c7409c5d26b00b",
            "Changed Mathlib lock")
    for name, revision in revisions.items():
        root = ROOT / ".lake/packages" / name
        require(command(["git", "-C", root, "rev-parse", "HEAD"]).decode().strip() == revision,
                f"Wrong project dependency {name}")
    env = lean_env(ROOT, dict(os.environ))
    # Import only external dependencies and the pin, never an earlier example.
    paths = env["LEAN_PATH"].split(os.pathsep)
    paths.remove(str(ROOT / ".lake/build/lib/lean"))
    env.update(LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
    return env


def preview(source, *, accepted=True, library="Init.Data.Function"):
    proc = subprocess.run([PREVIEW, "library-proof"], input=source.encode(), capture_output=True,
                          timeout=60)
    result = json.loads(proc.stdout)
    require(not proc.stderr and result["verified"] is False, "Unexpected verification claim")
    if accepted:
        require(proc.returncode == 0 and result["state"] == "pending" and result["complete"]
                and not result["diagnostics"], f"Rejected manuscript {result['diagnostics']}")
        mir, out = result["mir"], result["emission"]
        require(mir["revision"] == digest(source.encode()) and mir["unit"] == out["module"]
                and mir["verified"] is False, "Changed input")
        imports = [library] if isinstance(library, str) else list(library)
        prefix = "".join("import «" + name.replace(".", "».«") + "»\n" for name in imports)
        require(imports and out["imports"] == imports and out["code"].startswith(
                prefix + "set_option autoImplicit false\n"), "Foreign function library")
    else:
        require(proc.returncode == 2 and result["state"] == "rejected" and not result["complete"]
                and result["mir"] is None and result["emission"] is None and result["diagnostics"],
                "Expected rejection without emission")
    return result


def recover(out, *, library="Init.Data.Function"):
    data = encode({"code": out["code"], "module": out["module"]})
    result = json.loads(command([PREVIEW, "library-import"], payload=data))
    require(result["state"] == "pending" and result["verified"] is False and not result["diagnostics"]
            and result["inputSHA256"] == digest(out["code"].encode()), "Unexpected reverse conversion")
    replay = preview(result["source"], library=library)
    require(replay["emission"] == result["emission"] and replay["mir"] == result["mir"]
            and result["emission"]["code"] == out["code"], "Changed round trip")
    return result


def inspect(code, expected, compiled, *, environment=None):
    """Check fixed test sources in a fresh environment before observing their terms."""
    require(all(re.fullmatch(r"[A-Za-z_][\w.]*", n, re.ASCII) for n in [*expected, *compiled]),
            "Unexpected inspection name")
    version = command(["lean", "--version"]).decode()
    require("version 4.19.0," in version and "commit 6caaee842e94" in version, "Wrong Lean pin")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        search = [str(path)]
        if environment is not None:
            search.extend(environment["LEAN_PATH"].split(os.pathsep))
        env = dict(os.environ if environment is None else environment, LEAN_PATH=os.pathsep.join(search))
        (path / "Input.lean").write_text(code, encoding="utf-8")
        observer = ("import Input\n" + INSPECT.read_text()
                    + "\nrun_meta do Lath.Reference.inspectValues `Input "
                    + name_array(expected) + " " + name_array(compiled) + "\n")
        (path / "Observe.lean").write_text(observer, encoding="utf-8")
        for args in (["-o", "Input.olean", "Input.lean"], ["Observe.lean"]):
            result = subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=path, env=env,
                                    capture_output=True, timeout=240)
            require(result.returncode == 0 and not (result.stdout + result.stderr).strip(),
                    f"Failed Lean endpoint {(result.stdout + result.stderr)[-1000:]!r}")
        lines = (path / "LathValues.jsonl").read_text().splitlines()
    require(len(lines) == len(expected), "Missing checked declaration")
    records = {}
    for name, line in zip(expected, lines, strict=True):
        tag, payload = line.split(" ", 1)
        row = json.loads(payload)
        require(tag == "Lath." + expected[name] and row["name"] == name, "Substituted declaration")
        info = summarize(row)
        print(" ", tag, name, "type", info["type"]["core"], "value", info["body"]["core"],
              "axioms", info["axioms"], flush=True)
        records[name] = row
    return records


def composition_artifacts(name):
    # Exact additional definitions observed in the 4.19 module, all unsafe
    # and produced by its code generator. No additional user name is admitted.
    return tuple(name + s for s in ("._cstage1", "._cstage2", "._rarg._cstage2"))


def shape(graph):
    """Read bound indices and binder visibility directly from checked Core."""
    def visit(i):
        n = graph["nodes"][i]
        kind = n["kind"]
        if kind == "bvar":
            return n["index"]
        if kind == "sort":
            return n["level"]
        visibility = n["binderInfo"].removeprefix("Lean.BinderInfo.")
        if kind == "app":
            return kind, visibility, visit(n["function"]), visit(n["argument"])
        require(kind in {"forall", "lambda"}, "Unexpected function term")
        return kind, visibility, visit(n["domain"]), visit(n["body"])
    return visit(graph["root"])


def check_composition(record):
    observed = summarize(record)
    require(record["levelParams"] == ["u", "v", "w"], "Changed universe order")
    require(not any(record[k] for k in ("axioms", "typeDependencies", "proofDependencies",
                                        "typeInstances", "bodyInstances")), "Unexpected dependency")
    # A, B, C introduce three independent levels. Under the binder f the
    # next arrow also refers two binders back on each side. At x, A is
    # four away, and in the result C is three away.
    arrow = ("forall", "default", 2, 2)
    domains = [("implicit", {"succ": {"param": u}}) for u in ("u", "v", "w")]
    domains += [("default", arrow), ("default", arrow), ("default", 4)]
    target = 3
    value = ("app", "default", 1, ("app", "default", 2, 0))
    for visibility, domain in reversed(domains):
        target = ("forall", visibility, domain, target)
        value = ("lambda", visibility, domain, value)
    require(shape(record["typeExpr"]) == target, "Changed composition type")
    require(shape(record["bodyExpr"]) == value, "Changed composition value")
    return observed["type"]["core"], observed["body"]["core"]
